//! Raft composite spec: the stage-1 transpiled layer.
//!
//! The legacy half of the 2026-09-08 split: the composite message handlers
//! (`LHandle*Msg`, Phase 27), the strict single-term actions whose ensures the
//! generated code carries (`LSendAppendEntriesStrict`, `LFollowerAppendEntriesStrict`,
//! `LHandleAppendRejectStrict`), `LReceiveVoteAndBecomeLeader`,
//! `LTryAdvanceCommitIndex`, `LHandleMessage` and `LNext`.
//! src/generated/Raft/raft_gen.rs is transpiled from raft.rs plus this file
//! (transpiler `--extra-input`); the oracle in raft_refinement.rs proves each
//! composite step refines `LNextAtomic`.
//!
//! Nothing here is a ghost-log refinement target for the raft-rs port: the
//! general actions in raft.rs subsume the strict ones (the oracle proves
//! each strict step is one general step, within `oracle_domain`).

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use vstd::prelude::*;

verus! {
    /// Leader sends AppendEntries to a follower
    /// Sends entries starting from the next_index for that follower
    // @automan predicate(s: in, s_: out, c: in, follower: in, entry_value: in, entry_change: in, prev_log_index: in, prev_log_term: in, has_entry: in, sent_packets: out)
    pub open spec fn LSendAppendEntriesStrict(s: LState, s_: LState, c: LConstants, follower: int, entry_value: int, entry_change: LConfChange, prev_log_index: int, prev_log_term: int, has_entry: bool, sent_packets: Seq<LRaftMessage>, ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        &&& follower != c.my_id // [S8, T1]
        // Log-consistency constraints: message parameters match the leader's log
        &&& prev_log_index >= 0
        &&& s.log.len() >= prev_log_index + ae_entry_count(has_entry)
        &&& (prev_log_index > 0 ==> s.log[prev_log_index - 1].term == prev_log_term)
        &&& (has_entry ==> s.log[prev_log_index].value == entry_value)
        &&& (has_entry ==> s.log[prev_log_index].change == entry_change)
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
        &&& s_.pending_reads == s.pending_reads
        &&& s_.served_ctxs == s.served_ctxs
        &&& s_.config == s.config
        &&& s_.outgoing == s.outgoing
        &&& s_.conf_index == s.conf_index
        &&& s_.conf_committed == s.conf_committed   // [S9 §4f]
        &&& s_.accepted == s.accepted
        &&& s_.durable_len == s.durable_len   // [S8]
        &&& s_.sent_len == sent_after(s, prev_log_index + ae_entry_count(has_entry))
        &&& sent_packets == seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: prev_log_index,
            prev_term: prev_log_term,
            entry_term: s.current_term,
            value: entry_value,
            entry_change: entry_change,
            has_entry: has_entry,
            leader_commit: s.commit_index,
            read_ctx: 0int,
        }]
    }

    /// Follower handles AppendEntries: accepts entries if term >= current_term
    /// Simplified: appends single entry if has_entry, updates commit_index
    // @automan predicate(s: in, s_: out, c: in, ae_term: in, ae_leader: in, ae_prev_index: in, ae_prev_term: in, ae_value: in, ae_change: in, ae_has_entry: in, ae_leader_commit: in, sent_packets: out)
    pub open spec fn LFollowerAppendEntriesStrict(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_value: int, ae_change: LConfChange, ae_has_entry: bool, ae_leader_commit: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& ae_term >= s.current_term
        // Accept: step down to follower if needed, append entry
        &&& s_.current_term == ae_term
        &&& s_.role is Follower
        &&& s_.has_voted == step_down_if_needed(s, ae_term).has_voted
        &&& s_.voted_for == step_down_if_needed(s, ae_term).voted_for
        &&& s_.log == (if ae_has_entry {
            s.log.push(LLogEntry { term: ae_term, value: ae_value, change: ae_change })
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
        &&& s_.pending_reads == Seq::<LReadReq>::empty()
        &&& s_.served_ctxs == Set::<int>::empty()
        // [S9, RaftOR] an eager node activates the configuration entry it appends
        &&& (c.conf_eager ==> conf_loaded(s))
        &&& s_.config == ae_conf_after(c, s, s.log.len() as int, ae_term, ae_change, ae_has_entry).0
        &&& s_.outgoing == ae_conf_after(c, s, s.log.len() as int, ae_term, ae_change, ae_has_entry).1
        &&& s_.conf_index == ae_conf_after(c, s, s.log.len() as int, ae_term, ae_change, ae_has_entry).2
        &&& conf_committed_step_ok(c, s_, ae_conf_committed_after(c, s, s.log.len() as int, ae_term, ae_change, ae_has_entry))   // [S9 §4f]
        // [S6] the accepted prefix: the entry's position (max with the current
        // one), or, for a heartbeat, the current one (reset by a step-down)
        &&& s_.accepted == (if ae_has_entry { ae_accepted_after(s, ae_term, s.log.len() as int + 1) } else { accepted_after_step_down(s, ae_term) })
        // [S8] the appended entry is durable when the reply is sent; a follower sends nothing
        &&& s_.durable_len == (if ae_has_entry { s.log.len() as int + 1 } else { s.durable_len })
        &&& s_.sent_len == 0int
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: (if ae_has_entry {
                s.log.len() as int + 1
            } else { ae_prev_index as int }),
            follower: c.my_id,
            read_ctx: 0int,
        }]
    }

    /// Handle a failed AppendEntries response: backtrack next_index
    // @automan predicate(s: in, s_: out, c: in, resp_term: in, resp_success: in, resp_match_index: in, resp_follower: in, follower: in, sent_packets: out)
    pub open spec fn LHandleAppendRejectStrict(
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
        &&& s_.pending_reads == s.pending_reads
        &&& s_.served_ctxs == s.served_ctxs
        &&& s_.config == s.config
        &&& s_.outgoing == s.outgoing
        &&& s_.conf_index == s.conf_index
        &&& s_.conf_committed == s.conf_committed   // [S9 §4f]
        &&& s_.accepted == s.accepted
        &&& s_.durable_len == s.durable_len   // [S8]
        &&& s_.sent_len == s.sent_len
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    // ---------------------------------------------------------------
    // Composite message handlers (Phase 27.1)
    //
    // Each incorporates step-down + guard checks + state transition
    // into a single action, matching the host.rs handler logic.
    // Guard failure yields s_ == s_mid && sent_packets == empty.
    // ---------------------------------------------------------------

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
        } else if !candidate_log_ok(s_mid, last_log_term, last_log_index) {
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
    // @automan predicate(s: in, s_: out, c: in, ae_term: in, ae_leader: in, ae_prev_index: in, ae_prev_term: in, ae_value: in, ae_change: in, ae_has_entry: in, ae_leader_commit: in, sent_packets: out)
    pub open spec fn LHandleAppendEntriesMsg(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_value: int, ae_change: LConfChange, ae_has_entry: bool, ae_leader_commit: int,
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
                read_ctx: 0int,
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
                read_ctx: 0int,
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
                read_ctx: 0int,
            }]
        } else {
            // Accept: delegate to atomic follower append entries
            LFollowerAppendEntriesStrict(s_mid, s_, c, ae_term, ae_leader, ae_prev_index,
                                   ae_prev_term, ae_value, ae_change, ae_has_entry,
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
        &&& s_.pending_reads == Seq::<LReadReq>::empty()
        &&& s_.served_ctxs == Set::<int>::empty()
        &&& s_.config == s.config
        &&& s_.outgoing == s.outgoing
        &&& s_.conf_index == s.conf_index
        &&& s_.conf_committed == s.conf_committed   // [S9 §4f]
        &&& s_.accepted == s.log.len() as int   // [S6]
        &&& s_.durable_len == s.durable_len   // [S8]
        &&& s_.sent_len == 0int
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
        } else if election_quorum_after(s_mid, voter) {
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
            LHandleAppendRejectStrict(s_mid, s_, c, term, success, match_index,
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
            LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } =>
                LHandleRequestVoteMsg(s, s_, c, term, candidate, last_log_index,
                                      last_log_term, sent_packets),
            LRaftMessage::VoteResponse { term, granted, voter } =>
                LHandleVoteResponseMsg(s, s_, c, term, granted, voter, sent_packets),
            // The composite (transpiled) layer is the single-term fragment: it
            // reads the entry's term as the leader's. Messages with
            // entry_term != term are outside its domain (see the oracle).
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term,
                                          value, entry_change, has_entry, leader_commit, .. } =>
                LHandleAppendEntriesMsg(s, s_, c, term, leader, prev_index, prev_term,
                                        value, entry_change, has_entry, leader_commit, sent_packets),
            LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                LHandleAppendResponseMsg(s, s_, c, term, success, match_index,
                                         follower, sent_packets),
            // The composite (stage-1) layer never shares commit positions and
            // ignores them on receipt.
            LRaftMessage::CommitInfo { .. } =>
                LIgnoreMessage(s, s_, c, sent_packets),
            // [A8] The composite layer takes no reads either.
            LRaftMessage::ReadIndexResp { .. } =>
                LIgnoreMessage(s, s_, c, sent_packets),
            // [A10] Nor snapshots: a stutter (the port takes them, `LInstallSnapshot`).
            LRaftMessage::Snapshot { .. } =>
                LIgnoreMessage(s, s_, c, sent_packets),
        }
    }

    /// [A7] Ignore a message: no state change, nothing sent.
    // @automan predicate(s: in, s_: out, c: in, sent_packets: out)
    pub open spec fn LIgnoreMessage(
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s_ == s
        &&& sent_packets == Seq::<LRaftMessage>::empty()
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
        // Timer-driven actions. [A9] a campaign needs the election guards (a voter
        // of the applied configuration, no committed change waiting to be applied).
        ||| exists |new_term: int, sent_packets: Seq<LRaftMessage>| LTimeout(s, s_, c, new_term, sent_packets) && timeout_ok(s, c)
        ||| exists |value: int, sent_packets: Seq<LRaftMessage>|
                LClientRequest(s, s_, c, value, sent_packets)
        ||| exists |follower: int, entry_value: int, entry_change: LConfChange, prev_log_index: int, prev_log_term: int,
                    has_entry: bool, sent_packets: Seq<LRaftMessage>|
                LSendAppendEntriesStrict(s, s_, c, follower, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, sent_packets)
        // Composite message dispatch (replaces individual message handlers)
        ||| exists |msg: LRaftMessage, sent_packets: Seq<LRaftMessage>|
                LHandleMessage(s, s_, c, msg, sent_packets)
        // Composite commit advancement (replaces LAdvanceCommitIndex)
        ||| exists |new_commit_index: int, sent_packets: Seq<LRaftMessage>|
                LTryAdvanceCommitIndex(s, s_, c, new_commit_index, sent_packets)
    }
}
