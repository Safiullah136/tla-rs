use crate::protocol::Raft::types::*;
use vstd::prelude::*;

verus! {
    /// Helper: increment a u64 by 1 in spec mode, staying in u64
    pub open spec fn u64_inc(x: u64) -> u64 { (x + 1) as u64 }
    /// Helper: decrement a u64 by 1 in spec mode, staying in u64
    pub open spec fn u64_dec(x: u64) -> u64 { (x - 1) as u64 }

    /// Initialize the Raft protocol state
    /// Server starts as Follower with empty log, no votes, term 0
    // @automan predicate(s: out, c: in)
    pub open spec fn LInit(s: LState, c: LConstants) -> bool {
        &&& s.current_term == 0int
        &&& s.role is Follower
        &&& s.has_voted == false
        &&& s.voted_for == 0int
        &&& s.log == Seq::<LLogEntry>::empty()
        &&& s.commit_index == 0int
        &&& s.votes_granted == Set::<int>::empty()
        &&& s.match_index == Map::<u64, u64>::empty()
        &&& s.next_index == Map::<u64, u64>::empty()
    }

    /// Timeout: a Follower or Candidate starts a new election
    /// Increments term, becomes Candidate, votes for self, sends RequestVote
    // @automan predicate(s: in, s_: out, c: in, sent_packets: out)
    pub open spec fn LTimeout(s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& s.role is Follower || s.role is Candidate
        &&& s_.current_term == s.current_term + 1
        &&& s_.role is Candidate
        &&& s_.has_voted == true
        &&& s_.voted_for == c.my_id
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == Set::<int>::empty().insert(c.my_id)
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == seq![LRaftMessage::RequestVote {
            term: s.current_term + 1,
            candidate: c.my_id,
            // RequestVote must carry the candidate's current last-log summary.
            last_log_index: s.log.len() as int,
            last_log_term: if s.log.len() == 0 {
                0int
            } else {
                s.log[s.log.len() - 1].term
            },
            // raft-rs's campaign attaches the candidate's commit position
            // (round-3 hardening, H3: consumed by LCommitByVote).
            commit: s.commit_index,
            commit_term: if s.commit_index == 0 {
                0int
            } else {
                s.log[s.commit_index - 1].term
            },
        }]
    }

    /// Grant a vote to a candidate and send VoteResponse
    // @automan predicate(s: in, s_: out, c: in, candidate_term: in, candidate_last_log_term: in, candidate_last_log_index: in, candidate_id: in, sent_packets: out)
    pub open spec fn LGrantVote(
        s: LState, s_: LState, c: LConstants,
        candidate_term: int, candidate_last_log_term: int, candidate_last_log_index: int,
        candidate_id: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& candidate_term >= s.current_term
        &&& !s.has_voted || s.voted_for == candidate_id
        // State updates
        &&& s_.current_term == candidate_term
        &&& s_.role is Follower
        &&& s_.has_voted == true
        &&& s_.voted_for == candidate_id
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == seq![LRaftMessage::VoteResponse {
            term: candidate_term,
            granted: true,
            voter: c.my_id,
            commit: 0int,
            commit_term: 0int,
        }]
    }

    /// Reject a vote request (A0.5 hardening, raft.tla's RequestVoteResponse
    /// with voteGranted=FALSE): stale term, already voted for another
    /// candidate, or candidate's log not up-to-date. State unchanged; sends
    /// the refusal (raft-rs always responds; previously unmodeled).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LRejectVote(
        s: LState, s_: LState, c: LConstants,
        candidate_term: int, candidate_last_log_term: int, candidate_last_log_index: int,
        candidate_id: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& ({
            ||| candidate_term < s.current_term
            ||| s.has_voted && s.voted_for != candidate_id
            ||| !log_up_to_date(s, candidate_last_log_term, candidate_last_log_index)
        })
        &&& s_ == s
        // raft-rs attaches the voter's commit position to a refusal (H3).
        &&& sent_packets == seq![LRaftMessage::VoteResponse {
            term: s.current_term,
            granted: false,
            voter: c.my_id,
            commit: s.commit_index,
            commit_term: commit_term_of(s),
        }]
    }

    /// Abdicate a candidacy (A0.5 hardening): a candidate returns to Follower
    /// at the SAME term (raft-rs does this on a majority of vote rejections).
    /// has_voted / voted_for are deliberately RETAINED -- resetting them at an
    /// unchanged term would permit double voting; only the vote tally clears.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LLoseElection(
        s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Candidate
        &&& s_ == (LState {
            role: LServerRole::Follower,
            votes_granted: Set::<int>::empty(),
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Receive a vote granted response
    // @automan predicate(s: in, s_: out, c: in, vote_term: in, vote_granted: in, voter: in, sent_packets: out)
    pub open spec fn LReceiveVoteGranted(
        s: LState, s_: LState, c: LConstants,
        vote_term: int, vote_granted: bool, voter: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Candidate
        &&& vote_granted == true
        &&& c.servers.contains(voter)
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted.insert(voter)
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Become leader after receiving a quorum of votes
    /// Initializes match_index and next_index. Uses Set::len() for quorum check.
    // @automan predicate(s: in, s_: out, c: in, sent_packets: out)
    pub open spec fn LBecomeLeader(s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& s.role is Candidate
        &&& s.votes_granted.len() >= c.quorum_size
        &&& s_.current_term == s.current_term
        &&& s_.role is Leader
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == Map::<u64, u64>::empty()
        &&& s_.next_index == Map::<u64, u64>::empty()
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Client request: leader appends a new entry to its log
    // @automan predicate(s: in, s_: out, c: in, value: in, sent_packets: out)
    pub open spec fn LClientRequest(
        s: LState, s_: LState, c: LConstants, value: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log.push(LLogEntry { term: s.current_term, value: value })
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Leader sends AppendEntries to a follower
    /// Sends entries starting from the next_index for that follower
    // @automan predicate(s: in, s_: out, c: in, follower: in, entry_value: in, prev_log_index: in, prev_log_term: in, has_entry: in, sent_packets: out)
    pub open spec fn LSendAppendEntries(
        s: LState, s_: LState, c: LConstants,
        follower: int, entry_value: int, prev_log_index: int, prev_log_term: int,
        has_entry: bool, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        // Log-consistency constraints: message parameters match the leader's log
        &&& prev_log_index >= 0
        &&& s.log.len() >= prev_log_index + ae_entry_count(has_entry)
        &&& (prev_log_index > 0 ==> s.log[prev_log_index - 1].term == prev_log_term)
        &&& (has_entry ==> s.log[prev_log_index].value == entry_value)
        // Entry term must match leader's current term. This ensures
        // replicated entries have the correct term (ae_term == entry's original term),
        // which is needed for LogMatching. In the simplified spec (no log truncation),
        // the leader only replicates entries from its current term.
        &&& (has_entry ==> s.log[prev_log_index].term == s.current_term)
        // Frame
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: prev_log_index,
            prev_term: prev_log_term,
            entry_term: s.current_term,
            value: entry_value,
            has_entry: has_entry,
            leader_commit: s.commit_index,
        }]
    }

    /// Consistency of one AppendEntries payload with the leader's log: the
    /// carried entry is `s.log[prev_log_index]` with its OWN term (H7: a new
    /// leader replicates entries created in earlier terms), and the prev
    /// summary matches. Shared by the general send actions.
    pub open spec fn ae_payload_ok(
        s: LState, entry_term: int, entry_value: int,
        prev_log_index: int, prev_log_term: int, has_entry: bool,
    ) -> bool {
        &&& prev_log_index >= 0
        &&& s.log.len() >= prev_log_index + ae_entry_count(has_entry)
        &&& (prev_log_index > 0 ==> s.log[prev_log_index - 1].term == prev_log_term)
        &&& (has_entry ==> s.log[prev_log_index].term == entry_term)
        &&& (has_entry ==> s.log[prev_log_index].value == entry_value)
    }

    /// A heartbeat (no entry, prev 0) may only carry a commit position the
    /// follower is known to have replicated: raft-rs sends
    /// `min(pr.matched, committed)`. Without this bound a follower whose log
    /// diverges from the leader's beyond what it has acknowledged could
    /// commit its own uncommitted tail (an unsoundness of the previous spec,
    /// closed only by the composite layer's control flow).
    pub open spec fn heartbeat_commit_ok(s: LState, follower: int, leader_commit: int) -> bool {
        ||| leader_commit == 0
        ||| (0 <= follower <= u64::MAX as int
            && s.match_index.contains_key(follower as u64)
            && leader_commit <= s.match_index[follower as u64] as int)
    }

    /// Leader sends AppendEntries, general form (round-3 hardening, H7):
    /// the entry may come from an earlier term (raft-rs `send_append` from
    /// next_idx), and the carried commit may be any position up to the
    /// leader's own (raft-rs heartbeats carry `min(matched, committed)`).
    /// No bookkeeping change (raft-rs probe state / heartbeats).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LSendAppendEntriesAny(
        s: LState, s_: LState, c: LConstants,
        follower: int, entry_term: int, entry_value: int,
        prev_log_index: int, prev_log_term: int, has_entry: bool,
        leader_commit: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        &&& ae_payload_ok(s, entry_term, entry_value, prev_log_index, prev_log_term, has_entry)
        &&& 0 <= leader_commit <= s.commit_index
        &&& (!has_entry && prev_log_index == 0 ==> heartbeat_commit_ok(s, follower, leader_commit))
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: prev_log_index,
            prev_term: prev_log_term,
            entry_term: entry_term,
            value: entry_value,
            has_entry: has_entry,
            leader_commit: leader_commit,
        }]
    }

    /// Leader sends AppendEntries with OPTIMISTIC next_index advance (A0.5
    /// hardening; generalized in round 3 like LSendAppendEntriesAny):
    /// raft-rs in replicate state moves next_idx forward at send time rather
    /// than waiting for the response. Entry required; the bookkeeping advance
    /// is to prev_log_index + 2 (one entry sent). A separate atomic action so
    /// the strict variant -- which the generated code ensures -- stays untouched.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LSendAppendEntriesAdvance(
        s: LState, s_: LState, c: LConstants,
        follower: int, entry_term: int, entry_value: int,
        prev_log_index: int, prev_log_term: int, leader_commit: int,
        follower_u64: u64, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        &&& follower_u64 as int == follower
        &&& ae_payload_ok(s, entry_term, entry_value, prev_log_index, prev_log_term, true)
        &&& 0 <= leader_commit <= s.commit_index
        &&& prev_log_index + 2 <= u64::MAX as int
        &&& s_ == (LState {
            next_index: s.next_index.insert(follower_u64, (prev_log_index + 2) as u64),
            ..s
        })
        &&& sent_packets == seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: prev_log_index,
            prev_term: prev_log_term,
            entry_term: entry_term,
            value: entry_value,
            has_entry: true,
            leader_commit: leader_commit,
        }]
    }

    /// Handle a failed AppendEntries response with a FLEXIBLE backtrack (A0.5
    /// hardening): raft-rs jumps next_index using the response's reject hint
    /// rather than decrementing by one. Backtrack policy is bookkeeping, not
    /// safety; any in-range target is allowed. A separate atomic action so the
    /// strict decrement-by-one variant stays untouched.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LHandleAppendRejectTo(
        s: LState, s_: LState, c: LConstants,
        resp_term: int, resp_success: bool, resp_match_index: int, resp_follower: int,
        follower: u64, new_next_index: u64, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& resp_success == false
        &&& c.servers.contains(follower as int)
        &&& new_next_index >= 1
        &&& new_next_index as int <= s.log.len() + 1
        &&& s_ == (LState {
            next_index: s.next_index.insert(follower, new_next_index),
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Follower handles AppendEntries: accepts entries if term >= current_term
    /// Simplified: appends single entry if has_entry, updates commit_index
    // @automan predicate(s: in, s_: out, c: in, ae_term: in, ae_leader: in, ae_prev_index: in, ae_prev_term: in, ae_value: in, ae_has_entry: in, ae_leader_commit: in, sent_packets: out)
    pub open spec fn LFollowerAppendEntries(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_value: int, ae_has_entry: bool, ae_leader_commit: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& ae_term >= s.current_term
        // Accept: step down to follower if needed, append entry
        &&& s_.current_term == ae_term
        &&& s_.role is Follower
        &&& s_.has_voted == step_down_if_needed(s, ae_term).has_voted
        &&& s_.voted_for == step_down_if_needed(s, ae_term).voted_for
        &&& s_.log == (if ae_has_entry {
            s.log.push(LLogEntry { term: ae_term, value: ae_value })
        } else { s.log })
        &&& s_.commit_index == (if ae_leader_commit > s.commit_index {
            if ae_has_entry {
                if ae_leader_commit <= s.log.len() + 1 { ae_leader_commit } else { (s.log.len() + 1) as int }
            } else {
                if ae_leader_commit <= s.log.len() { ae_leader_commit } else { s.log.len() as int }
            }
        } else { s.commit_index })
        &&& s_.votes_granted == step_down_if_needed(s, ae_term).votes_granted
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: (if ae_has_entry {
                s.log.len() as int + 1
            } else { ae_prev_index as int }),
            follower: c.my_id,
        }]
    }

    /// Hardening (stage-2 Phase 0, per raft.tla 5.3): prev-log consistency --
    /// the follower has a matching entry at ae_prev_index. Mirrors the
    /// composite handler's reject condition exactly (its negation).
    pub open spec fn prev_log_ok(s: LState, ae_prev_index: int, ae_prev_term: int) -> bool {
        ae_prev_index > 0 ==> (
            ae_prev_index <= s.log.len()
            && s.log[ae_prev_index - 1].term == ae_prev_term
        )
    }

    /// Hardening: without log truncation, an entry may only extend the log at
    /// its end (guards LogMatching). Mirrors the composite handler's third
    /// reject condition (its negation).
    pub open spec fn append_pos_ok(s: LState, ae_prev_index: int, ae_has_entry: bool) -> bool {
        ae_has_entry ==> ae_prev_index == s.log.len()
    }

    /// Reject an AppendEntries: stale term, prev-log mismatch, or wrong append
    /// position. State unchanged; sends AppendResponse{success: false},
    /// mirroring raft.tla's AppendEntriesResponse with success=FALSE and the
    /// composite handler's three reject branches. New atomic action
    /// (stage-2 Phase 0 hardening): previously these sends existed only in the
    /// composite layer.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LRejectAppendEntries(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_prev_index: int, ae_prev_term: int, ae_has_entry: bool,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& ({
            ||| ae_term < s.current_term
            ||| !prev_log_ok(s, ae_prev_index, ae_prev_term)
            ||| !append_pos_ok(s, ae_prev_index, ae_has_entry)
        })
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: s.current_term,
            success: false,
            match_index: 0int,
            follower: c.my_id,
        }]
    }

    /// Handle a successful AppendEntries response from a follower
    /// Updates match_index and next_index for the responding server
    // @automan predicate(s: in, s_: out, c: in, resp_term: in, resp_success: in, resp_match_index: in, resp_follower: in, follower: in, new_match_index: in, sent_packets: out)
    pub open spec fn LHandleAppendResponse(
        s: LState, s_: LState, c: LConstants,
        resp_term: int, resp_success: bool, resp_match_index: int, resp_follower: int,
        follower: u64, new_match_index: u64, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& resp_success == true
        &&& c.servers.contains(follower as int)
        &&& new_match_index as int >= 0int
        &&& new_match_index as int <= s.log.len()
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index =~= s.match_index.insert(follower, new_match_index)
        &&& s_.next_index =~= s.next_index.insert(follower, u64_inc(new_match_index))
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Handle a failed AppendEntries response: backtrack next_index
    // @automan predicate(s: in, s_: out, c: in, resp_term: in, resp_success: in, resp_match_index: in, resp_follower: in, follower: in, sent_packets: out)
    pub open spec fn LHandleAppendReject(
        s: LState, s_: LState, c: LConstants,
        resp_term: int, resp_success: bool, resp_match_index: int, resp_follower: int,
        follower: u64, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& resp_success == false
        &&& c.servers.contains(follower as int)
        // Backtrack next_index for this follower
        &&& s_.next_index =~= (if s.next_index.dom().contains(follower) && s.next_index[follower] > 0 {
            s.next_index.insert(follower, u64_dec(s.next_index[follower]))
        } else {
            s.next_index
        })
        // Frame
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == s.match_index
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Advance commit index: leader commits entries replicated on a quorum.
    /// Requires a quorum of servers to have replicated log up to new_commit_index:
    /// the leader itself counts (it has the entry), and followers are tracked
    /// via match_index.
    // @automan predicate(s: in, s_: out, c: in, new_commit_index: in, sent_packets: out)
    pub open spec fn LAdvanceCommitIndex(
        s: LState, s_: LState, c: LConstants,
        new_commit_index: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& new_commit_index > s.commit_index
        &&& new_commit_index <= s.log.len()
        &&& s.log[new_commit_index - 1].term == s.current_term
        // Quorum replication guard: at least quorum_size servers have the entry
        &&& replicator_count(s, c, new_commit_index) >= c.quorum_size
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == new_commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Step down: a server discovers a higher term and becomes Follower
    // @automan predicate(s: in, s_: out, c: in, new_term: in, sent_packets: out)
    pub open spec fn LStepDown(
        s: LState, s_: LState, c: LConstants, new_term: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& new_term > s.current_term
        &&& s_.current_term == new_term
        &&& s_.role is Follower
        &&& s_.has_voted == false
        &&& s_.voted_for == 0int
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == Set::<int>::empty()
        &&& s_.match_index == s.match_index
        &&& s_.next_index == s.next_index
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Spec helper: the term of the entry at the commit position (0 when
    /// nothing is committed) -- raft-rs `RaftLog::commit_info().1`.
    pub open spec fn commit_term_of(s: LState) -> int {
        if s.commit_index == 0 { 0int } else { s.log[s.commit_index - 1].term }
    }

    /// The new commit index after accepting an AppendEntries whose payload
    /// ends at `last_new_index` (raft-rs `maybe_append`:
    /// `commit_to(min(m.commit, last_new_index))`, where `commit_to` never
    /// moves backwards).
    pub open spec fn ae_new_commit(s: LState, ae_leader_commit: int, last_new_index: int) -> int {
        let target = if ae_leader_commit <= last_new_index { ae_leader_commit } else { last_new_index };
        if target > s.commit_index { target } else { s.commit_index }
    }

    /// The follower's log after accepting one AppendEntries payload at
    /// `ae_prev_index` (raft-rs `maybe_append` / `find_conflict` /
    /// `truncate_and_append`): no entry -> unchanged; entry at the end ->
    /// appended; an existing entry with the same term -> unchanged (H1,
    /// duplicate delivery); a conflicting entry -> the tail from that index
    /// is discarded and the entry appended (H2).
    pub open spec fn ae_new_log(
        s: LState, ae_prev_index: int, ae_entry_term: int, ae_value: int, ae_has_entry: bool,
    ) -> Seq<LLogEntry> {
        let e = LLogEntry { term: ae_entry_term, value: ae_value };
        if !ae_has_entry {
            s.log
        } else if ae_prev_index == s.log.len() {
            s.log.push(e)
        } else if s.log[ae_prev_index].term == ae_entry_term {
            s.log
        } else {
            s.log.take(ae_prev_index).push(e)
        }
    }

    /// The truncation guard (round-3 hardening, H2): a conflicting entry may
    /// only be overwritten at or beyond the follower's commit index. raft-rs
    /// treats a conflict at or below `committed` as fatal, so this is the
    /// precise dual of that check.
    pub open spec fn truncate_ok(
        s: LState, ae_prev_index: int, ae_entry_term: int, ae_has_entry: bool,
    ) -> bool {
        (ae_has_entry && ae_prev_index < s.log.len()
            && s.log[ae_prev_index].term != ae_entry_term)
        ==> ae_prev_index >= s.commit_index
    }

    /// Follower accepts AppendEntries, general form (round-3 hardening,
    /// H1/H2/H7): the entry carries its own term; an existing identical entry
    /// is kept, a conflicting tail is truncated. Same step-down semantics as
    /// LFollowerAppendEntries. The prev-log guard is part of the action; the
    /// stale-term reject and the shortcut for an already-committed prefix are
    /// LRejectAppendEntries / LFollowerStaleAppend.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LFollowerAppendEntriesAny(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_entry_term: int, ae_value: int, ae_has_entry: bool, ae_leader_commit: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, ae_term);
        let last_new_index = ae_prev_index + ae_entry_count(ae_has_entry);
        &&& ae_term >= s.current_term
        &&& ae_prev_index >= 0
        &&& prev_log_ok(s, ae_prev_index, ae_prev_term)
        &&& truncate_ok(s, ae_prev_index, ae_entry_term, ae_has_entry)
        &&& s_ == (LState {
            current_term: ae_term,
            role: LServerRole::Follower,
            has_voted: s_mid.has_voted,
            voted_for: s_mid.voted_for,
            votes_granted: s_mid.votes_granted,
            log: ae_new_log(s, ae_prev_index, ae_entry_term, ae_value, ae_has_entry),
            commit_index: ae_new_commit(s, ae_leader_commit, last_new_index),
            ..s
        })
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: last_new_index,
            follower: c.my_id,
        }]
    }

    /// Follower answers an AppendEntries whose prev position lies below its
    /// commit index without consulting the log (round-3 hardening, H4;
    /// raft-rs `handle_append_entries`: `m.index < committed`): state
    /// unchanged apart from the step-down, success with match = commit_index.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LFollowerStaleAppend(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_prev_index: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, ae_term);
        &&& ae_term >= s.current_term
        &&& 0 <= ae_prev_index < s.commit_index
        &&& s_ == (LState {
            current_term: ae_term,
            role: LServerRole::Follower,
            has_voted: s_mid.has_voted,
            voted_for: s_mid.voted_for,
            votes_granted: s_mid.votes_granted,
            ..s
        })
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: s.commit_index,
            follower: c.my_id,
        }]
    }

    /// Advance the commit index from the commit position carried by a vote
    /// message (round-3 hardening, H3; raft-rs `maybe_commit_by_vote`): if
    /// the local entry at that position has the advertised term, everything
    /// up to it is known committed. Triggered by a RequestVote or a
    /// VoteResponse; the vote handling itself is a separate action.
    /// `vote_term` is the message's term: raft-rs runs this after the
    /// term prelude, so the receiver's term is already at least the message's
    /// (the safety proof's commit witness relies on that order).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LCommitByVote(
        s: LState, s_: LState, c: LConstants,
        vote_term: int, vote_commit: int, vote_commit_term: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& vote_term <= s.current_term
        // raft-rs returns early for a leader; a leader's commit index is only
        // ever advanced by its own quorum count (the history records rely on it).
        &&& !(s.role is Leader)
        &&& vote_commit > s.commit_index
        &&& vote_commit <= s.log.len()
        &&& s.log[vote_commit - 1].term == vote_commit_term
        &&& s_ == (LState { commit_index: vote_commit, ..s })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    // ---------------------------------------------------------------
    // Composite message handlers (Phase 27.1)
    //
    // Each incorporates step-down + guard checks + state transition
    // into a single action, matching the host.rs handler logic.
    // Guard failure yields s_ == s_mid && sent_packets == empty.
    // ---------------------------------------------------------------

    /// Spec helper: number of entries in an AppendEntries message.
    pub open spec fn ae_entry_count(has_entry: bool) -> int {
        if has_entry { 1int } else { 0int }
    }

    /// Spec helper: count of servers that have replicated log up to `idx`.
    /// The leader itself counts (it has the entry), and followers are tracked
    /// via match_index. Used as a transpiler-friendly replacement for the
    /// existential quorum quantifier in LAdvanceCommitIndex.
    pub open spec fn replicator_count(s: LState, c: LConstants, idx: int) -> int {
        c.servers.filter(|v: int|
            v == c.my_id
            || (s.match_index.contains_key(v as u64)
                && s.match_index[v as u64] as int >= idx)
        ).len() as int
    }

    /// Spec helper: compute step-down intermediate state.
    /// If new_term > current_term, become Follower and reset voting state.
    /// Otherwise, return s unchanged.
    // @automan helper(s: in, new_term: in) -> LState
    pub open spec fn step_down_if_needed(s: LState, new_term: int) -> LState {
        if new_term > s.current_term {
            LState {
                current_term: new_term,
                role: LServerRole::Follower,
                has_voted: false,
                voted_for: 0int,
                votes_granted: Set::<int>::empty(),
                ..s
            }
        } else {
            s
        }
    }

    /// Spec helper: check if candidate's log is at least as up-to-date as ours.
    // @automan helper(s: in, candidate_last_log_term: in, candidate_last_log_index: in) -> bool
    pub open spec fn log_up_to_date(
        s: LState, candidate_last_log_term: int, candidate_last_log_index: int,
    ) -> bool {
        let my_last_log_term: int = if s.log.len() == 0 {
            0int
        } else {
            s.log[s.log.len() - 1].term
        };
        candidate_last_log_term > my_last_log_term
            || (candidate_last_log_term == my_last_log_term
                && candidate_last_log_index >= s.log.len())
    }

    /// Handle RequestVote: step down if higher term, check guards, grant vote or no-op.
    // @automan predicate(s: in, s_: out, c: in, term: in, candidate_id: in, last_log_index: in, last_log_term: in, sent_packets: out)
    pub open spec fn LHandleRequestVoteMsg(
        s: LState, s_: LState, c: LConstants,
        term: int, candidate_id: int, last_log_index: int, last_log_term: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, term);
        if term < s_mid.current_term {
            // Stale term after possible step-down: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if s_mid.has_voted && s_mid.voted_for != candidate_id {
            // Already voted for different candidate: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if !log_up_to_date(s_mid, last_log_term, last_log_index) {
            // Candidate's log not up-to-date: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else {
            // All guards pass: grant vote
            LGrantVote(s_mid, s_, c, term, last_log_term, last_log_index,
                       candidate_id, sent_packets)
        }
    }

    /// Handle AppendEntries: step down if higher term, check guards, append or reject.
    // @automan predicate(s: in, s_: out, c: in, ae_term: in, ae_leader: in, ae_prev_index: in, ae_prev_term: in, ae_value: in, ae_has_entry: in, ae_leader_commit: in, sent_packets: out)
    pub open spec fn LHandleAppendEntriesMsg(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_value: int, ae_has_entry: bool, ae_leader_commit: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, ae_term);
        if ae_term < s_mid.current_term {
            // Stale term: send failure response
            &&& s_ == s_mid
            &&& sent_packets == seq![LRaftMessage::AppendResponse {
                term: s_mid.current_term,
                success: false,
                match_index: 0int,
                follower: c.my_id,
            }]
        } else if ae_prev_index > 0 && (
            ae_prev_index > s_mid.log.len()
            || s_mid.log[ae_prev_index - 1].term != ae_prev_term
        ) {
            // Prev-log consistency check failed (Raft paper 5.3):
            // follower doesn't have a matching entry at prev_log_index
            &&& s_ == s_mid
            &&& sent_packets == seq![LRaftMessage::AppendResponse {
                term: s_mid.current_term,
                success: false,
                match_index: 0int,
                follower: c.my_id,
            }]
        } else if ae_has_entry && ae_prev_index != s_mid.log.len() {
            // Log index mismatch: entry would go to the wrong index.
            // Without log truncation, the follower can only accept entries that
            // extend its log at the correct position (prev_index == log.len()).
            // This guards LogMatching: entries are always placed at the index
            // matching the leader's log.
            &&& s_ == s_mid
            &&& sent_packets == seq![LRaftMessage::AppendResponse {
                term: s_mid.current_term,
                success: false,
                match_index: 0int,
                follower: c.my_id,
            }]
        } else {
            // Accept: delegate to atomic follower append entries
            LFollowerAppendEntries(s_mid, s_, c, ae_term, ae_leader, ae_prev_index,
                                   ae_prev_term, ae_value, ae_has_entry,
                                   ae_leader_commit, sent_packets)
        }
    }

    /// Receive vote and become leader: add vote, then transition to leader role.
    /// Combines LReceiveVoteGranted + LBecomeLeader into a single atomic action.
    // @automan predicate(s: in, s_: out, c: in, vote_term: in, vote_granted: in, voter: in, sent_packets: out)
    pub open spec fn LReceiveVoteAndBecomeLeader(
        s: LState, s_: LState, c: LConstants,
        vote_term: int, vote_granted: bool, voter: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Candidate
        &&& vote_granted == true
        &&& c.servers.contains(voter)
        &&& s_.current_term == s.current_term
        &&& s_.role is Leader
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted.insert(voter)
        &&& s_.match_index == Map::<u64, u64>::empty()
        &&& s_.next_index == Map::<u64, u64>::empty()
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Handle VoteResponse: step down if higher term, add vote, check quorum, become leader.
    // @automan predicate(s: in, s_: out, c: in, term: in, granted: in, voter: in, sent_packets: out)
    pub open spec fn LHandleVoteResponseMsg(
        s: LState, s_: LState, c: LConstants,
        term: int, granted: bool, voter: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, term);
        if !(s_mid.role is Candidate) {
            // Not a candidate (stepped down or was follower/leader): no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if term < s_mid.current_term {
            // Stale term (vote from a previous election): no-op
            // This matches real Raft: candidates ignore VoteResponses from old terms.
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if !granted {
            // Vote denied: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if !c.servers.contains(voter) {
            // Unknown voter: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if s_mid.votes_granted.insert(voter).len() >= c.quorum_size {
            // Quorum reached: add vote and become leader
            LReceiveVoteAndBecomeLeader(s_mid, s_, c, term, granted, voter, sent_packets)
        } else {
            // Below quorum: just receive vote
            LReceiveVoteGranted(s_mid, s_, c, term, granted, voter, sent_packets)
        }
    }

    /// Handle AppendResponse: step down if higher term, update match/next_index or backtrack.
    // @automan predicate(s: in, s_: out, c: in, term: in, success: in, match_index: in, follower_id: in, sent_packets: out)
    pub open spec fn LHandleAppendResponseMsg(
        s: LState, s_: LState, c: LConstants,
        term: int, success: bool, match_index: int, follower_id: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, term);
        if !(s_mid.role is Leader) {
            // Not leader (stepped down): no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if !c.servers.contains(follower_id) {
            // Unknown follower: no-op
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if follower_id < 0 || follower_id > u64::MAX as int {
            // Reject an out-of-range wire ID before converting it to u64.
            &&& s_ == s_mid
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else if success {
            // Success path: update match_index and next_index
            if match_index < 0 || match_index > u64::MAX as int {
                // Reject an out-of-range wire value before converting it to u64.
                &&& s_ == s_mid
                &&& sent_packets == Seq::<LRaftMessage>::empty()
            } else {
                let follower = follower_id as u64;
                let new_match_index = match_index as u64;
                if new_match_index as int > s_mid.log.len() {
                // match_index out of bounds: no-op
                    &&& s_ == s_mid
                    &&& sent_packets == Seq::<LRaftMessage>::empty()
                } else {
                    LHandleAppendResponse(s_mid, s_, c, term, success, match_index,
                                          follower_id, follower, new_match_index,
                                          sent_packets)
                }
            }
        } else {
            // Failure path: backtrack next_index
            let follower = follower_id as u64;
            LHandleAppendReject(s_mid, s_, c, term, success, match_index,
                                follower_id, follower, sent_packets)
        }
    }

    // ---------------------------------------------------------------
    // Commit index advancement (Phase 27.2)
    //
    // Combines guard check + LAdvanceCommitIndex into one composite
    // action. The spec requires quorum replication (via existential
    // quantification over a quorum set); the implementation computes
    // the concrete quorum via match_index scanning in host.rs.
    // ---------------------------------------------------------------

    /// Advance commit index: combines guard check + LAdvanceCommitIndex.
    /// If not leader or new_commit_index is not an advancement, stutter.
    /// LAdvanceCommitIndex requires quorum replication; the exec code
    /// computes the concrete quorum via the match_index scan loop.
    // @automan predicate(s: in, s_: out, c: in, new_commit_index: in, sent_packets: out)
    pub open spec fn LTryAdvanceCommitIndex(
        s: LState, s_: LState, c: LConstants,
        new_commit_index: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        if !(s.role is Leader) || new_commit_index <= s.commit_index {
            // Not leader or no advancement: stutter
            &&& s_ == s
            &&& sent_packets == Seq::<LRaftMessage>::empty()
        } else {
            // Valid advancement: delegate to LAdvanceCommitIndex
            LAdvanceCommitIndex(s, s_, c, new_commit_index, sent_packets)
        }
    }

    // ---------------------------------------------------------------
    // Message dispatch (Phase 27.3)
    //
    // Top-level dispatch from incoming message to composite handler,
    // analogous to RSL's LReplicaNextProcessPacket.
    // ---------------------------------------------------------------

    /// Dispatch an incoming message to the appropriate composite handler.
    // @automan predicate(s: in, s_: out, c: in, msg: in, sent_packets: out)
    pub open spec fn LHandleMessage(
        s: LState, s_: LState, c: LConstants,
        msg: LRaftMessage,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        match msg {
            LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term, commit, commit_term } =>
                LHandleRequestVoteMsg(s, s_, c, term, candidate, last_log_index,
                                      last_log_term, sent_packets),
            LRaftMessage::VoteResponse { term, granted, voter, .. } =>
                LHandleVoteResponseMsg(s, s_, c, term, granted, voter, sent_packets),
            // The composite (transpiled) layer is the single-term fragment: it
            // reads the entry's term as the leader's. Messages with
            // entry_term != term are outside its domain (see the oracle).
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term,
                                          value, has_entry, leader_commit } =>
                LHandleAppendEntriesMsg(s, s_, c, term, leader, prev_index, prev_term,
                                        value, has_entry, leader_commit, sent_packets),
            LRaftMessage::AppendResponse { term, success, match_index, follower } =>
                LHandleAppendResponseMsg(s, s_, c, term, success, match_index,
                                         follower, sent_packets),
        }
    }

    // ---------------------------------------------------------------
    // Next-state relation (Phase 27.4)
    //
    // Uses composite message handlers and commit advancement instead
    // of individual atomic actions. Timer-driven actions are unchanged.
    // ---------------------------------------------------------------

    /// Next-state relation: disjunction of all possible transitions.
    /// Uses composite message dispatch + commit advancement (Phases 27.2-27.4).
    pub open spec fn LNext(s: LState, s_: LState, c: LConstants) -> bool {
        // Timer-driven actions (unchanged)
        ||| exists |sent_packets: Seq<LRaftMessage>| LTimeout(s, s_, c, sent_packets)
        ||| exists |value: int, sent_packets: Seq<LRaftMessage>|
                LClientRequest(s, s_, c, value, sent_packets)
        ||| exists |follower: int, entry_value: int, prev_log_index: int, prev_log_term: int,
                    has_entry: bool, sent_packets: Seq<LRaftMessage>|
                LSendAppendEntries(s, s_, c, follower, entry_value, prev_log_index,
                                   prev_log_term, has_entry, sent_packets)
        // Composite message dispatch (replaces individual message handlers)
        ||| exists |msg: LRaftMessage, sent_packets: Seq<LRaftMessage>|
                LHandleMessage(s, s_, c, msg, sent_packets)
        // Composite commit advancement (replaces LAdvanceCommitIndex)
        ||| exists |new_commit_index: int, sent_packets: Seq<LRaftMessage>|
                LTryAdvanceCommitIndex(s, s_, c, new_commit_index, sent_packets)
    }
}
