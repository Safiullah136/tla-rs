//! Raft atomic spec: the refinement target of the ghost-log method.
//!
//! Every action here is one that the gated raft-rs core (election +
//! replication + commit, see docs/ghost-log/raftrs/port-audit.md section 3) closes a
//! ghost-log segment to; `LNextAtomic` in raft_refinement.rs is their
//! disjunction (17 branches). Actions carrying an `// @automan` directive are additionally
//! transpiled for the stage-1 host (src/generated/Raft/raft_gen.rs); the ones
//! marked "Refinement-target only" are not.
//!
//! The stage-1 composite layer (transpiled message handlers, the strict
//! single-term variants they ensure, and `LNext`) lives in raft_composite.rs.
//!
//! Form: every action states its post-state as one struct equality. The
//! refinement-target-only actions write `s_ == (LState { changed, ..s })`;
//! the transpiled ones list every field (`s_ == (LState { all fields })`),
//! which the transpiler reads as per-field assignments -- its struct-update
//! path does not carry the Arc wrapping, set-mutation hoisting and overflow
//! guards of the field-wise path. LHandleAppendResponse alone stays
//! field-wise, for the `=~=` its map updates need in the generated proof.
//! Naming: `L`-prefixed CamelCase names are actions (the transpiler's
//! `spec_prefix`, mapped to `C...` exec functions); snake_case names are pure
//! helpers, grouped below into guards (`..._ok`) and effects (`..._after`,
//! `..._of`).
//! Message-handler actions take every message field as a parameter even
//! where the effect ignores it: those parameters are the binding surface
//! for the disjunct-level guards (LNextAtomic) and for ghost_log's
//! label_compatible, which pins a label to the message that triggered it.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::read_index::read_ctxs;
use vstd::prelude::*;

verus! {

    // ----------------------------------------------------------------------
    // Actions: election
    // ----------------------------------------------------------------------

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
        &&& s.pending_reads == Seq::<LReadReq>::empty()
        &&& s.served_ctxs == Set::<int>::empty()
        &&& s.config == Set::<int>::empty()   // [A9] no configuration loaded yet (LLoadConfig)
        &&& s.outgoing == Set::<int>::empty()   // [A9-2] stable
        &&& s.conf_index == 0int
        &&& s.conf_committed == 0int   // [S9 §4f]
        &&& s.accepted == 0int   // [S6] nothing accepted yet
        &&& s.durable_len == 0int   // [S8] an empty log is durable
        &&& s.sent_len == 0int
    }

    /// [A9] The node loads its initial configuration from its store (raft-rs
    /// `Raft::new`: the tracker is restored from the stored ConfState). Until
    /// then the configuration is empty: the node cannot campaign (it is not a
    /// voter), win, or commit (no majority of the empty set is ever reached).
    // Refinement-target only (not transpiled).
    pub open spec fn LLoadConfig(s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& s.config == Set::<int>::empty()
        &&& s.conf_index == 0int
        &&& s_ == (LState { config: c.init_config, ..s })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Timeout: a Follower or Candidate starts a new election
    /// Moves to a higher term, becomes Candidate, votes for self, sends RequestVote.
    /// [S2, RaftOR] The new term is any term above the current one, not only the
    /// next (openraft's adv mode campaigns at `(term + 1, self)`, which under the
    /// ballot encoding is a jump over the ballots of the other nodes).
    pub open spec fn LTimeout(s: LState, s_: LState, c: LConstants, new_term: int, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& s.role is Follower || s.role is Candidate
        &&& new_term > s.current_term
        // [S8, RaftOR] a candidate campaigns with a durable log: the log it offers
        // (and takes to its term as leader) must survive a crash
        &&& s.durable_len == s.log.len()
        &&& s_ == (LState {
            current_term: new_term,
            role: LServerRole::Candidate,
            has_voted: true,
            voted_for: c.my_id,
            log: s.log,
            commit_index: s.commit_index,
            votes_granted: Set::<int>::empty().insert(c.my_id),
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: 0int,   // [S6] a new term: nothing accepted from its leader yet
            durable_len: s.durable_len,
            sent_len: 0int,   // [S8]
        })
        &&& sent_packets == seq![LRaftMessage::RequestVote {
            term: new_term,
            candidate: c.my_id,
            // RequestVote must carry the candidate's current last-log summary.
            last_log_index: s.log.len() as int,
            last_log_term: if s.log.len() == 0 {
                0int
            } else {
                s.log[s.log.len() - 1].term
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
        &&& s_ == (LState {
            current_term: candidate_term,
            role: LServerRole::Follower,
            has_voted: true,
            voted_for: candidate_id,
            log: s.log,
            commit_index: s.commit_index,
            votes_granted: s.votes_granted,
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: accepted_after_step_down(s, candidate_term),   // [S6]
            durable_len: s.durable_len,
            sent_len: 0int,   // [S8]
        })
        &&& sent_packets == seq![LRaftMessage::VoteResponse {
            term: candidate_term,
            granted: true,
            voter: c.my_id,
        }]
    }

    /// Reject a vote request (A0.5 hardening, raft.tla's RequestVoteResponse
    /// with voteGranted=FALSE). State unchanged; sends the refusal.
    /// Unguarded (A3 pre-audit B1): refusing a vote is always safe -- it only
    /// withholds a grant and the refusal is counted by nobody -- and raft-rs
    /// refuses for a reason raft.tla does not have (a leader is already known
    /// at this term), which this state cannot see. raft.tla's three reasons
    /// (stale term, already voted for another, log not up-to-date) are what
    /// the composite layer and the specimen exercise; they are the negation
    /// of LGrantVote's guard.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LRejectVote(
        s: LState, s_: LState, c: LConstants,
        candidate_term: int, candidate_last_log_term: int, candidate_last_log_index: int,
        candidate_id: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s_ == s
        // raft-rs attaches the voter's commit position to a refusal (H3).
        &&& sent_packets == seq![LRaftMessage::VoteResponse {
            term: s.current_term,
            granted: false,
            voter: c.my_id,
        }]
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
        &&& s_ == (LState {
            current_term: s.current_term,
            role: s.role,
            has_voted: s.has_voted,
            voted_for: s.voted_for,
            log: s.log,
            commit_index: s.commit_index,
            votes_granted: s.votes_granted.insert(voter),
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: s.pending_reads,
            served_ctxs: s.served_ctxs,
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: s.accepted,
            durable_len: s.durable_len,
            sent_len: s.sent_len,
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Become leader after receiving a quorum of votes
    /// Initializes match_index and next_index. Uses Set::len() for quorum check.
    // @automan predicate(s: in, s_: out, c: in, sent_packets: out)
    pub open spec fn LBecomeLeader(s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& s.role is Candidate
        &&& election_quorum_ok(s)   // [A9] a majority of the applied configuration voted
        &&& s_ == (LState {
            current_term: s.current_term,
            role: LServerRole::Leader,
            has_voted: s.has_voted,
            voted_for: s.voted_for,
            log: s.log,
            commit_index: s.commit_index,
            votes_granted: s.votes_granted,
            match_index: Map::<u64, u64>::empty(),
            next_index: Map::<u64, u64>::empty(),
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: s.log.len() as int,   // [S6] a leader's own log is its accepted prefix
            durable_len: s.durable_len,   // [S8] a candidate's log is durable (LTimeout)
            sent_len: 0int,
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Step aside: a server returns to Follower at its CURRENT term, dropping
    /// its vote tally and its reads; the vote it cast stays, the log, the
    /// commit index and the match / next tables are what they were (spec
    /// simplification, 2026-09-25: one action for a candidate that gives up its
    /// election on a majority of refusals -- A0.5's LLoseElection -- and a
    /// leader whose check_quorum found too few active followers -- A7-4's
    /// LAbdicate). Giving up leadership or a candidacy is always safe: the
    /// votes of this term are spent, so no second leader can arise at it, and
    /// nothing committed is forgotten. When to step aside is implementation
    /// policy, not safety content, so the action has no guard.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LStepAside(
        s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s_ == (LState {
            role: LServerRole::Follower,
            votes_granted: Set::<int>::empty(),
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            accepted: accepted_after_step_aside(s),   // [S6, O9]
            sent_len: 0int,   // [S8]
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Step down: a server discovers a higher term and becomes Follower
    // @automan predicate(s: in, s_: out, c: in, new_term: in, sent_packets: out)
    pub open spec fn LStepDown(
        s: LState, s_: LState, c: LConstants, new_term: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& new_term > s.current_term
        &&& s_ == (LState {
            current_term: new_term,
            role: LServerRole::Follower,
            has_voted: false,
            voted_for: 0int,
            log: s.log,
            commit_index: s.commit_index,
            votes_granted: Set::<int>::empty(),
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: 0int,   // [S6]
            durable_len: s.durable_len,
            sent_len: 0int,   // [S8]
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    // ----------------------------------------------------------------------
    // Sharing and learning commit positions (spec simplification, 2026-09-24;
    // replaces the round-3 LCommitByVote and the [A7] pre-vote actions).
    // raft-rs attaches "what I know is committed" to vote requests, vote
    // refusals and pre-vote messages, and the receiver adopts the position
    // when its own log agrees. Original Raft has no such message; the model
    // gives it one general mechanism instead of a per-message rule.
    // Refinement-target only (not transpiled).
    // ----------------------------------------------------------------------

    /// A commit position this server may vouch for: at or below its commit
    /// index, with that entry's term (0/0 for "nothing").
    pub open spec fn commit_info_of(s: LState, commit: int, commit_term: int) -> bool {
        &&& 0 <= commit <= s.commit_index
        &&& commit_term == (if commit == 0 { 0int } else { s.log[commit - 1].term })
    }

    /// Share a commit position: any server, any time, nothing changes. The
    /// one packet is broadcast (the composition delivers it anywhere).
    pub open spec fn LShareCommit(
        s: LState, s_: LState, c: LConstants, commit: int, commit_term: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& commit_info_of(s, commit, commit_term)
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::CommitInfo {
            term: s.current_term,
            commit: commit,
            commit_term: commit_term,
        }]
    }

    /// Learn a commit position (raft-rs `maybe_commit_by_vote`, and the
    /// follower's `maybe_commit(m.index, m.term)` on a read answer): if the
    /// local entry at that position has the advertised term, everything up to
    /// it is known committed. `info_term` is the message's term; the safety
    /// proof's commit witness (ServerCommitPrefix) needs it at most the
    /// receiver's, which the term prelude guarantees for every message but a
    /// pre-vote request (gate row B26; dropping the bound is a separate proof
    /// project, roadmap.md).
    pub open spec fn LLearnCommit(
        s: LState, s_: LState, c: LConstants,
        info_term: int, commit: int, commit_term: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& info_term <= s.current_term
        // [S10, RaftOR] a leader learns too (openraft: a leader's commit follows the cluster commit it receives, also
        // from an older leader's refused message), positions of earlier terms only (its own term's commit is its
        // quorum count), and no configuration entry (the membership proof reads a leader's commit of one as its own
        // quorum count)
        &&& s.role is Leader ==> commit_term < s.current_term
                // [S9, RaftOR] at commit only: an eager configuration is never applied from the commit index
                && (!c.conf_eager ==> forall |j: int| #![trigger s.log[j]] s.commit_index <= j < commit ==> s.log[j].change is NoChange)
        &&& commit > s.commit_index
        &&& commit <= s.log.len()
        &&& s.log[commit - 1].term == commit_term
        &&& s_ == (LState { commit_index: commit, conf_committed: s_.conf_committed, ..s })
        &&& conf_committed_step_ok(c, s_, s.conf_committed)   // [S9 §4f] the commit may reach the active entry
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    // ---------------------------------------------------------------
    // [A10] Snapshots (raft-spec.md section 9): a leader sends a committed prefix
    // of its log; a follower installs it, or only learns its position. The
    // spec's log stays one complete sequence.
    // ---------------------------------------------------------------

    /// [A10] A leader sends a snapshot: any committed prefix of its log, to a
    /// server other than itself (raft-rs `prepare_send_snapshot` sends the
    /// storage's snapshot, an applied position, when the follower's next index
    /// was compacted away or on request). No state change.
    pub open spec fn LSendSnapshot(
        s: LState, s_: LState, c: LConstants,
        follower: int, snap_index: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        &&& follower != c.my_id
        &&& 0 < snap_index <= s.commit_index
        &&& snap_index <= s.log.len()
        &&& s_ == (LState { sent_len: sent_after(s, snap_index), ..s })   // [S8] the prefix sent
        &&& sent_packets == seq![LRaftMessage::Snapshot {
            term: s.current_term, index: snap_index, snap_term: s.log[snap_index - 1].term,
            prefix: s.log.take(snap_index),
        }]
    }

    /// [A10] The configuration a log prefix yields: `config_after` /
    /// `outgoing_after` folded over its configuration entries, in order, from
    /// the initial configuration (what applying the prefix in log order leaves).
    pub open spec fn prefix_config(c: LConstants, log: Seq<LLogEntry>) -> (Set<int>, Set<int>)
        decreases log.len(),
    {
        if log.len() == 0 {
            (c.init_config, Set::<int>::empty())
        } else {
            let prev = prefix_config(c, log.drop_last());
            let change = log.last().change;
            if change is NoChange {
                prev
            } else {
                (config_after(prev.0, prev.1, change), outgoing_after(prev.0, prev.1, change))
            }
        }
    }

    /// [A10] The position of the last configuration entry of a log (0 if none).
    pub open spec fn last_conf_index(log: Seq<LLogEntry>) -> int
        decreases log.len(),
    {
        if log.len() == 0 {
            0int
        } else if !(log.last().change is NoChange) {
            log.len() as int
        } else {
            last_conf_index(log.drop_last())
        }
    }

    /// [A10] A follower receives a snapshot at its term (raft-rs `restore`, in
    /// `step_follower`: a higher term steps the node down first, a candidate at
    /// the same term steps aside first, a lower term is a dropped packet).
    /// Three outcomes: the follower declines it and nothing changes (raft-rs:
    /// below its commit index, or a snapshot whose configuration does not
    /// contain it; any reason is allowed); else, if the log matches the
    /// snapshot's position, only the commit index moves there; else the log
    /// becomes the prefix, the commit index its length, and the configuration
    /// is recomputed from it. A matching snapshot never truncates the log
    /// (raft-rs replaces even a matching log for a node that asked for the
    /// snapshot, `request_snapshot`; the request is made at the node's last
    /// index, so the replacement is the same log, but the node cannot know
    /// that locally: the request stays outside the gate). The reply is an
    /// AppendResponse at the commit index after the step, claiming a match
    /// there when it is a real position (at 0 it claims none); [S5, RaftOR] or,
    /// when the snapshot's position lies within that commit index, at the
    /// snapshot's position (openraft's leader records the snapshot's last log
    /// id as the follower's match on the `{vote}` reply).
    pub open spec fn LInstallSnapshot(
        s: LState, s_: LState, c: LConstants,
        term: int, index: int, snap_term: int, prefix: Seq<LLogEntry>,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        ||| install_stale(s, s_, c, term, sent_packets)   // [S11, RaftOR]
        ||| install_at_term(s, s_, c, term, index, snap_term, prefix, sent_packets)
    }

    /// [S11, RaftOR] A snapshot of a lower term is refused with the receiver's term (the Raft paper's InstallSnapshot
    /// rule 1; openraft's `accept_vote` answers with its vote, which the sender reads as a higher term): the same
    /// reply as a stale append's refusal, nothing else changes.
    pub open spec fn install_stale(s: LState, s_: LState, c: LConstants, term: int, sent_packets: Seq<LRaftMessage>) -> bool {
        &&& term < s.current_term
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: s.current_term, success: false, match_index: 0int, follower: c.my_id, read_ctx: 0int,
        }]
    }

    /// [A10] The install at the receiver's term (the three outcomes above).
    pub open spec fn install_at_term(
        s: LState, s_: LState, c: LConstants,
        term: int, index: int, snap_term: int, prefix: Seq<LLogEntry>,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& term == s.current_term
        &&& s.role is Follower
        &&& prefix.len() == index
        &&& index >= 1
        &&& prefix[index - 1].term == snap_term
        &&& ({
            // [S8-2] in every outcome the reply's position (within the new commit index) is durable
            ||| s_ == (LState { durable_len: durable_covering(s, s.commit_index), ..s })
            ||| (s.commit_index <= index <= s.log.len() && s.log[index - 1].term == snap_term
                    && s_ == (LState { commit_index: index, accepted: install_accepted_after(s, index),
                                       durable_len: durable_covering(s, index),
                                       conf_committed: s_.conf_committed, ..s })
                    // [S9 §4f] the snapshot's membership, the content's last configuration entry, may become the
                    // known-committed one (openraft's `install_membership_snapshot`: by a greater log id)
                    && (s_.conf_committed == s.conf_committed || (c.conf_eager && s_.conf_committed == last_conf_index(prefix))))
            ||| (s.commit_index <= index && !(index <= s.log.len() && s.log[index - 1].term == snap_term)
                    && s_ == (LState {
                        log: prefix,
                        commit_index: index,
                        config: prefix_config(c, prefix).0,
                        outgoing: prefix_config(c, prefix).1,
                        conf_index: last_conf_index(prefix),
                        conf_committed: if c.conf_eager { last_conf_index(prefix) } else { s.conf_committed },   // [S9 §4f]
                        accepted: install_accepted_after(s, index),   // [S6]
                        durable_len: index,   // [S8] installed, and durable when the reply is sent
                        ..s
                    }))
        })
        &&& sent_packets.len() == 1
        &&& ({
            let m = sent_packets[0]->AppendResponse_match_index;
            &&& (m == s_.commit_index || (index <= s_.commit_index && m == index))
            &&& sent_packets[0] == LRaftMessage::AppendResponse {
                term: s.current_term, success: m > 0, match_index: m, follower: c.my_id, read_ctx: 0int,
            }
        })
    }

    // ----------------------------------------------------------------------
    // Actions: replication, leader side
    // ----------------------------------------------------------------------

    /// Client request: leader appends a new entry to its log
    // @automan predicate(s: in, s_: out, c: in, value: in, sent_packets: out)
    pub open spec fn LClientRequest(
        s: LState, s_: LState, c: LConstants, value: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& s_ == (LState {
            current_term: s.current_term,
            role: s.role,
            has_voted: s.has_voted,
            voted_for: s.voted_for,
            log: s.log.push(LLogEntry { term: s.current_term, value: value, change: LConfChange::NoChange }),
            commit_index: s.commit_index,
            votes_granted: s.votes_granted,
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: s.pending_reads,
            served_ctxs: s.served_ctxs,
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s.conf_committed,
            accepted: s.log.len() as int + 1,   // [S6] the leader accepts its own entry
            durable_len: s.durable_len,   // [S8] not yet durable (LFlush)
            sent_len: s.sent_len,
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Leader sends AppendEntries, general form (round-3 hardening, H7):
    /// the entry may come from an earlier term (raft-rs `send_append` from
    /// next_idx), and the carried commit may be any position up to the
    /// leader's own (raft-rs heartbeats carry `min(matched, committed)`).
    /// No bookkeeping change (raft-rs probe state / heartbeats). The message
    /// may carry the context of a pending read as a probe (`read_ctx != 0`;
    /// raft-rs: the heartbeat's `context`; A8's LSendReadProbe, folded in
    /// 2026-09-25).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LSendAppendEntries(
        s: LState, s_: LState, c: LConstants,
        follower: int, entry_term: int, entry_value: int, entry_change: LConfChange,
        prev_log_index: int, prev_log_term: int, has_entry: bool,
        leader_commit: int, read_ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        // [S8, RaftOR, T1] a leader never addresses itself (openraft's replication
        // streams are per remote node; raft-rs never sends to itself either): the
        // one tightening of the copy, recorded in spec/openraft-spec.md
        &&& follower != c.my_id
        &&& ae_payload_ok(s, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry)
        &&& (read_ctx != 0 ==> read_ctxs(s.pending_reads).contains(read_ctx))
        &&& 0 <= leader_commit <= s.commit_index
        // [A9] an append carrying an entry carries the leader's commit index itself
        // (raft-rs `send_append`: `m.commit = self.raft_log.committed`). Membership
        // safety needs it: whoever holds a configuration entry then knows the
        // previous one is committed (spec/raft-spec.md section 7.3, ConfCommitted).
        // [S6', RaftOR] only a configuration entry must carry the leader's commit
        // itself (membership safety reads it there); another entry may carry any
        // committed position, like a heartbeat (openraft's streams pair entries
        // with the commit they last saw, which may lag)
        // [S9, RaftOR] only at commit: an eager configuration is never applied from the
        // commit index, and its parent is committed by the cluster, which the proof reads
        // off the records instead (openraft-spec.md S9 §4e)
        &&& (has_entry && !(entry_change is NoChange) && !c.conf_eager ==> leader_commit == s.commit_index)
        // [S6, RaftOR] a heartbeat carries any committed position (openraft sends
        // its commit index; raft-rs's min(matched, committed) is a special case):
        // the follower bounds what it commits by its accepted prefix instead
        // (follower_commit_ok). raft-rs's bound, heartbeat_commit_ok, stays as
        // the composite layer's domain assumption.
        &&& s_ == (LState { sent_len: sent_after(s, prev_log_index + ae_entry_count(has_entry)), ..s })   // [S8] the prefix sent
        &&& sent_packets == seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: prev_log_index,
            prev_term: prev_log_term,
            entry_term: entry_term,
            value: entry_value,
            entry_change: entry_change,
            has_entry: has_entry,
            leader_commit: leader_commit,
            read_ctx: read_ctx,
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
        // Field-wise on purpose: the two map updates are stated with `=~=`,
        // which the transpiler-generated proof needs (a HashMap insert is
        // only extensionally equal to the spec's Map::insert); a struct
        // literal can only carry `==`.
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.has_voted == s.has_voted
        &&& s_.voted_for == s.voted_for
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.votes_granted == s.votes_granted
        &&& s_.match_index =~= s.match_index.insert(follower, new_match_index)
        &&& s_.next_index =~= s.next_index.insert(follower, u64_inc(new_match_index))
        &&& s_.pending_reads == s.pending_reads
        &&& s_.served_ctxs == s.served_ctxs
        &&& s_.config == s.config
        &&& s_.outgoing == s.outgoing
        &&& s_.conf_index == s.conf_index
        &&& s_.conf_committed == s.conf_committed   // [S9 §4f]
        &&& s_.accepted == s.accepted   // [S6]
        &&& s_.durable_len == s.durable_len   // [S8]
        &&& s_.sent_len == s.sent_len
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// Handle a failed AppendEntries response (A0.5 hardening): raft-rs jumps
    /// next_index using the response's reject hint rather than decrementing by
    /// one. Backtrack policy is bookkeeping, not safety; any in-range target is
    /// allowed (the decrement-by-one variant of the stage-1 host is
    /// `LHandleAppendRejectStrict` in raft_composite.rs).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LHandleAppendReject(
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
        // Quorum replication guard: a majority of the applied configuration has the entry
        &&& commit_quorum_ok(s, c, new_commit_index)
        &&& s_ == (LState {
            current_term: s.current_term,
            role: s.role,
            has_voted: s.has_voted,
            voted_for: s.voted_for,
            log: s.log,
            commit_index: new_commit_index,
            votes_granted: s.votes_granted,
            match_index: s.match_index,
            next_index: s.next_index,
            pending_reads: s.pending_reads,
            served_ctxs: s.served_ctxs,
            config: s.config,
            outgoing: s.outgoing,
            conf_index: s.conf_index,
            conf_committed: s_.conf_committed,   // [S9 §4f] below
            accepted: s.accepted,
            durable_len: s.durable_len,
            sent_len: s.sent_len,
        })
        &&& conf_committed_step_ok(c, s_, s.conf_committed)   // [S9 §4f] the commit may reach the active entry
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    // ----------------------------------------------------------------------
    // Actions: replication, follower side
    // ----------------------------------------------------------------------

    /// Follower accepts AppendEntries (round-3 hardening, H1/H2/H7): the
    /// entry carries its own term; an existing identical entry is kept, a
    /// conflicting tail is truncated. The step-down is folded in
    /// (step_down_if_needed). The prev-log guard is part of the action; the
    /// stale-term reject and the shortcut for an already-committed prefix are
    /// LRejectAppendEntries / LFollowerStaleAppend, a heartbeat is
    /// LFollowerHeartbeat.
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LFollowerAppendEntries(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
        ae_entry_term: int, ae_value: int, ae_change: LConfChange, ae_has_entry: bool, ae_leader_commit: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, ae_term);
        let last_new_index = ae_prev_index + ae_entry_count(ae_has_entry);
        &&& ae_term >= s.current_term
        &&& ae_prev_index >= 0
        // [S4, RaftOR] a prev below the commit index counts as matching without
        // looking at its term (openraft's `has_log_id`): the committed prefix is
        // in every leader's log, so it matches anyway (lemma_prev_below_commit_ok)
        &&& (prev_log_ok(s, ae_prev_index, ae_prev_term) || ae_prev_index < s.commit_index)
        &&& truncate_ok(s, ae_prev_index, ae_entry_term, ae_has_entry)
        // [S9, RaftOR] an eager node activates entries as it appends them, from its loaded configuration
        &&& (c.conf_eager ==> conf_loaded(s))
        &&& s_ == (LState {
            current_term: ae_term,
            role: LServerRole::Follower,
            has_voted: s_mid.has_voted,
            voted_for: s_mid.voted_for,
            votes_granted: s_mid.votes_granted,
            log: ae_log_after(s, ae_prev_index, ae_entry_term, ae_value, ae_change, ae_has_entry),
            commit_index: s_.commit_index,   // [S6] within follower_commit_ok below
            accepted: ae_accepted_after(s, ae_term, last_new_index),   // [S6]
            durable_len: ae_log_after(s, ae_prev_index, ae_entry_term, ae_value, ae_change, ae_has_entry).len() as int,   // [S8] durable when the reply is sent
            sent_len: 0int,
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            // [S9, RaftOR] a cut below the active configuration entry reverts it; an eager entry placed
            // by the step becomes active
            config: ae_conf_after(c, s, ae_prev_index, ae_entry_term, ae_change, ae_has_entry).0,
            outgoing: ae_conf_after(c, s, ae_prev_index, ae_entry_term, ae_change, ae_has_entry).1,
            conf_index: ae_conf_after(c, s, ae_prev_index, ae_entry_term, ae_change, ae_has_entry).2,
            conf_committed: s_.conf_committed,   // [S9 §4f] below
            ..s
        })
        // [S9 §4f, RaftOR] a placed configuration entry makes the active one the known-committed one (openraft's
        // `append`); a cut keeps it (the committed entry is never cut); the commit reaching the active entry may
        // make that one known committed (openraft's `commit`)
        &&& conf_committed_step_ok(c, s_, ae_conf_committed_after(c, s, ae_prev_index, ae_entry_term, ae_change, ae_has_entry))
        // [S6, RaftOR] the commit index moves within [the payload's reach, the
        // accepted prefix's reach] under the leader's commit; [S6', RaftOR] the
        // payload's reach binds only a configuration entry (membership safety
        // needs it there: whoever holds a configuration entry knows the previous
        // one is committed); otherwise the commit only does not move back
        // (openraft commits after the append, in a separate step, and a request's
        // commit may lag the leader's)
        &&& follower_commit_ok(s, s_.commit_index, ae_leader_commit, commit_reach(c.conf_eager, ae_has_entry, ae_change, last_new_index), ae_accepted_after(s, ae_term, last_new_index))
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: last_new_index,
            follower: c.my_id,
            read_ctx: 0int,
        }]
    }

    /// Follower handles a heartbeat: an entry-less AppendEntries at prev 0
    /// (raft-rs's MsgHeartbeat viewed as an AppendEntries). Same step-down as
    /// LFollowerAppendEntries; the log is untouched, the commit index moves
    /// within the accepted prefix ([S6, RaftOR] follower_commit_ok: openraft
    /// commits min(leader commit, accepted); raft-rs's min(leader commit, log
    /// end) under its sender bound lies in the range), and
    /// the success answer carries match 0 (raft-rs MsgHeartbeatResponse
    /// carries no match) and echoes the heartbeat's read context, if any
    /// (A8's LReadAck, folded in 2026-09-25: the echo is at the answer's term,
    /// which the step-down made the follower's own).
    // Refinement-target only (not transpiled): this action exists for the
    // ghost-log refinement and the atomic safety proof; no host code is
    // generated from it, so it carries no @automan directive.
    pub open spec fn LFollowerHeartbeat(
        s: LState, s_: LState, c: LConstants,
        ae_term: int, ae_leader_commit: int, ae_read_ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let s_mid = step_down_if_needed(s, ae_term);
        &&& ae_term >= s.current_term
        &&& s_ == (LState {
            current_term: ae_term,
            role: LServerRole::Follower,
            has_voted: s_mid.has_voted,
            voted_for: s_mid.voted_for,
            votes_granted: s_mid.votes_granted,
            commit_index: s_.commit_index,   // [S6] within follower_commit_ok below
            conf_committed: s_.conf_committed,   // [S9 §4f] below
            accepted: accepted_after_step_down(s, ae_term),   // [S6]
            sent_len: 0int,   // [S8]
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            ..s
        })
        &&& conf_committed_step_ok(c, s_, s.conf_committed)   // [S9 §4f]
        // [S6, RaftOR] the commit index moves at most to the accepted prefix's
        // reach under the leader's commit (a heartbeat proves no position itself)
        &&& follower_commit_ok(s, s_.commit_index, ae_leader_commit, 0int, accepted_after_step_down(s, ae_term))
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: 0int,
            follower: c.my_id,
            read_ctx: ae_read_ctx,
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
            accepted: accepted_after_step_down(s, ae_term),   // [S6]
            sent_len: 0int,   // [S8]
            durable_len: durable_covering(s, s.commit_index),   // [S8-2] the claimed position is durable
            pending_reads: Seq::<LReadReq>::empty(),
            served_ctxs: Set::<int>::empty(),
            ..s
        })
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: ae_term,
            success: true,
            match_index: s.commit_index,
            follower: c.my_id,
            read_ctx: 0int,
        }]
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
        ae_read_ctx: int, reply_ctx: int,
        sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& ({
            ||| ae_term < s.current_term
            ||| !prev_log_ok(s, ae_prev_index, ae_prev_term)
            ||| !append_pos_ok(s, ae_prev_index, ae_has_entry)
            // [A7] an entry-less append at prev 0 changes nothing either way; the
            // follower may answer it with a refusal at 0 (claiming no match). raft-rs's
            // success answer to it carries index 0, the same wire shape as its answer
            // to a stale leader under pre_vote / check_quorum; both read as this.
            // [S3', RaftOR] so may an append carrying an entry at prev 0: openraft
            // refuses it on a node that does not hold the initialization entry
            // (index 0, outside the view) yet, and the leader backs off to send it
            ||| ae_prev_index == 0
        })
        // [S3, RaftOR] the follower may drop the suffix that conflicts at prev
        &&& reject_truncates_ok(s, s_, ae_term, ae_prev_index, ae_prev_term)
        &&& s_ == (LState { log: s_.log, durable_len: (if s_.log == s.log { s.durable_len } else { durable_after_cut(s, s_.log.len() as int) }),   // [S8] a cut is durable
                config: conf_after_cut(c, s, s_.log.len() as int).0,   // [S9, RaftOR] a cut below the active entry reverts it
                outgoing: conf_after_cut(c, s, s_.log.len() as int).1,
                conf_index: conf_after_cut(c, s, s_.log.len() as int).2,
                conf_committed: conf_committed_after_cut(c, s, s_.log.len() as int),   // [S9 §4f]
                ..s })
        // [S3, RaftOR] the refusal may echo the request's read context when the
        // refusing node is at the request's term (openraft's heartbeat worker
        // acknowledges the read clock on the vote match, not on success)
        &&& (reply_ctx == 0 || (reply_ctx == ae_read_ctx && ae_term == s.current_term))
        &&& sent_packets == seq![LRaftMessage::AppendResponse {
            term: s.current_term,
            success: false,
            match_index: 0int,
            follower: c.my_id,
            read_ctx: reply_ctx,
        }]
    }

    /// [S3, RaftOR] A refusal leaves the log alone, or, when a leader of the
    /// follower's own term disagrees at `prev` (the entry there has another
    /// term), drops that entry and everything after it. The dropped suffix is
    /// above the commit index, as in `truncate_ok`. openraft's
    /// `following_handler::append_entries` truncates at `prev` before it refuses.
    pub open spec fn reject_truncates_ok(
        s: LState, s_: LState, ae_term: int, ae_prev_index: int, ae_prev_term: int,
    ) -> bool {
        ||| s_.log == s.log
        ||| (s.role is Follower
            && ae_term == s.current_term
            && 1 <= ae_prev_index <= s.log.len()
            && s.log[ae_prev_index - 1].term != ae_prev_term
            && ae_prev_index - 1 >= s.commit_index
            && s_.log == s.log.take(ae_prev_index - 1))
    }

    // ----------------------------------------------------------------------
    // Guards (`_ok`): pure predicates on the pre-state and the message
    // ----------------------------------------------------------------------

    /// Spec helper: check if candidate's log is at least as up-to-date as ours.
    // @automan helper(s: in, candidate_last_log_term: in, candidate_last_log_index: in) -> bool
    pub open spec fn candidate_log_ok(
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
    /// reject condition (its negation). Only the strict (single-term) layer
    /// needs it as an accept guard; LRejectAppendEntries keeps it as one of
    /// its reject reasons, which is why it stays in this file.
    pub open spec fn append_pos_ok(s: LState, ae_prev_index: int, ae_has_entry: bool) -> bool {
        ae_has_entry ==> ae_prev_index == s.log.len()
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

    /// raft-rs's heartbeat bound: a heartbeat (no entry, prev 0) carries a
    /// commit position the follower is known to have replicated,
    /// `min(pr.matched, committed)`. [S6, RaftOR] No longer the action's guard
    /// (the follower bounds its commit by its accepted prefix instead); kept
    /// as the composite layer's domain assumption (raft_refinement.rs).
    pub open spec fn heartbeat_commit_ok(s: LState, follower: int, leader_commit: int) -> bool {
        ||| leader_commit == 0
        ||| (0 <= follower <= u64::MAX as int
            && s.match_index.contains_key(follower as u64)
            && leader_commit <= s.match_index[follower as u64] as int)
    }

    /// Consistency of one AppendEntries payload with the leader's log: the
    /// carried entry is `s.log[prev_log_index]` with its OWN term (H7: a new
    /// leader replicates entries created in earlier terms), and the prev
    /// summary matches. Shared by the general send actions.
    pub open spec fn ae_payload_ok(
        s: LState, entry_term: int, entry_value: int, entry_change: LConfChange,
        prev_log_index: int, prev_log_term: int, has_entry: bool,
    ) -> bool {
        &&& prev_log_index >= 0
        &&& s.log.len() >= prev_log_index + ae_entry_count(has_entry)
        &&& (prev_log_index > 0 ==> s.log[prev_log_index - 1].term == prev_log_term)
        &&& (has_entry ==> s.log[prev_log_index].term == entry_term)
        &&& (has_entry ==> s.log[prev_log_index].value == entry_value)
        &&& (has_entry ==> s.log[prev_log_index].change == entry_change)   // [A9]
    }

    // ----------------------------------------------------------------------
    // Effects (`_after`, `_of`): the post-state pieces the actions assemble
    // ----------------------------------------------------------------------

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
                pending_reads: Seq::<LReadReq>::empty(),
                served_ctxs: Set::<int>::empty(),
                accepted: 0int,   // [S6]
                sent_len: 0int,   // [S8]
                ..s
            }
        } else {
            s
        }
    }

    /// Spec helper: number of entries in an AppendEntries message.
    pub open spec fn ae_entry_count(has_entry: bool) -> int {
        if has_entry { 1int } else { 0int }
    }

    /// The follower's log after accepting one AppendEntries payload at
    /// `ae_prev_index` (raft-rs `maybe_append` / `find_conflict` /
    /// `truncate_and_append`): no entry -> unchanged; entry at the end ->
    /// appended; an existing entry with the same term -> unchanged (H1,
    /// duplicate delivery); a conflicting entry -> the tail from that index
    /// is discarded and the entry appended (H2).
    pub open spec fn ae_log_after(
        s: LState, ae_prev_index: int, ae_entry_term: int, ae_value: int, ae_change: LConfChange, ae_has_entry: bool,
    ) -> Seq<LLogEntry> {
        let e = LLogEntry { term: ae_entry_term, value: ae_value, change: ae_change };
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

    /// The new commit index after accepting an AppendEntries whose payload
    /// ends at `last_new_index` (raft-rs `maybe_append`:
    /// `commit_to(min(m.commit, last_new_index))`, where `commit_to` never
    /// moves backwards).
    pub open spec fn ae_commit_after(s: LState, ae_leader_commit: int, last_new_index: int) -> int {
        let target = if ae_leader_commit <= last_new_index { ae_leader_commit } else { last_new_index };
        if target > s.commit_index { target } else { s.commit_index }
    }

    /// The follower's commit index after a heartbeat carrying `leader_commit`
    /// (raft-rs `handle_heartbeat`: `commit_to(m.commit)`, never backwards;
    /// the spec caps at the log length where raft-rs treats a commit past the
    /// last index as fatal): ae_commit_after with the payload ending at the
    /// follower's own log end.
    pub open spec fn heartbeat_commit_after(s: LState, ae_leader_commit: int) -> int {
        ae_commit_after(s, ae_leader_commit, s.log.len() as int)
    }

    /// [S6', RaftOR] The payload end the follower's commit must reach: a
    /// configuration entry's, or nothing (0: the commit only does not move back).
    /// [S9, RaftOR] Only at commit: an eager follower commits nothing on an append.
    pub open spec fn commit_reach(eager: bool, ae_has_entry: bool, ae_change: LConfChange, last_new_index: int) -> int {
        if !eager && ae_has_entry && !(ae_change is NoChange) { last_new_index } else { 0int }
    }

    /// [S6, RaftOR] The follower's commit index after an accept whose payload
    /// ends at `payload_end` (0 for a heartbeat) and whose accepted prefix is
    /// `accepted_`: at least the payload's own reach under the leader's commit
    /// (raft-rs: `commit_to(min(m.commit, last_new_index))`), at most the
    /// accepted prefix's (openraft: `min(leader_committed, accepted)`), never
    /// backwards. The accepted prefix agrees with the leader's log, so every
    /// value in the range is a committed prefix of the follower's log.
    pub open spec fn follower_commit_ok(s: LState, new_commit: int, ae_leader_commit: int, payload_end: int, accepted_: int) -> bool {
        &&& ae_commit_after(s, ae_leader_commit, payload_end) <= new_commit
        &&& new_commit <= ae_commit_after(s, ae_leader_commit, accepted_)
    }

    /// [S6, O9] The accepted prefix after stepping aside: a leader or candidate starts
    /// from nothing (openraft: the vote changes to the leader's); a follower keeps its
    /// prefix, since for it the step changes nothing of the log (raft-rs admits it as
    /// a no-op) and its acknowledged positions stay what a heartbeat's commit may reach.
    pub open spec fn accepted_after_step_aside(s: LState) -> int {
        if s.role is Follower { s.accepted } else { 0int }
    }

    /// [S6, RaftOR] The accepted prefix once a message at `term` has been
    /// handled: a higher term starts from nothing (openraft `accept_log_io`
    /// on a vote change records the new vote with no log position), else it
    /// is kept.
    pub open spec fn accepted_after_step_down(s: LState, term: int) -> int {
        if term > s.current_term { 0int } else { s.accepted }
    }

    /// [S6, RaftOR] The accepted prefix after accepting a payload that ends at
    /// `last_new_index` from the leader of `ae_term` (openraft `accept_log_io`:
    /// the larger of the current and the new position).
    pub open spec fn ae_accepted_after(s: LState, ae_term: int, last_new_index: int) -> int {
        let a = accepted_after_step_down(s, ae_term);
        if last_new_index >= a { last_new_index } else { a }
    }

    /// [S6, RaftOR] The accepted prefix after a snapshot at `index` has been
    /// matched or installed: the snapshot's position, if beyond the current one
    /// (openraft `install_full_snapshot`, the same `accept_log_io`).
    pub open spec fn install_accepted_after(s: LState, index: int) -> int {
        if index >= s.accepted { index } else { s.accepted }
    }

    /// [S8, RaftOR] The sent prefix after a send reaching `end`.
    pub open spec fn sent_after(s: LState, end: int) -> int {
        if end >= s.sent_len { end } else { s.sent_len }
    }

    /// [S8, RaftOR] The durable prefix after the log is cut to `n` entries
    /// (a cut is durable with the step: a follower's reply follows its IO).
    pub open spec fn durable_after_cut(s: LState, n: int) -> int {
        if s.durable_len <= n { s.durable_len } else { n }
    }

    /// [S8, RaftOR] Storage flushes more of the log: the durable prefix grows to
    /// any longer prefix (openraft: a `LocalIO` notification for a submitted
    /// log IO; raft-rs never takes this step, its log being durable with every
    /// change). No message, no other change.
    // Refinement-target only (not transpiled).
    pub open spec fn LFlush(
        s: LState, s_: LState, c: LConstants, new_len: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.durable_len < new_len <= s.log.len()
        &&& s_ == (LState { durable_len: new_len, ..s })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// [S8-2, RaftOR] The durable prefix after a reply that claims `pos`: the node
    /// has flushed up to it (a non-leader's reply position is durable when the
    /// reply is sent, S8-1).
    pub open spec fn durable_covering(s: LState, pos: int) -> int {
        if s.durable_len >= pos { s.durable_len } else { pos }
    }

    /// [S8-2, RaftOR] Position `j` of `log` (1-based) holds a configuration entry.
    pub open spec fn conf_entry(log: Seq<LLogEntry>, j: int) -> bool {
        1 <= j <= log.len() && !(log[j - 1].change is NoChange)
    }

    /// [S8-2, RaftOR] Every configuration entry of `log` that another one follows
    /// lies within `commit` (the proof's `conf_committed_log`).
    pub open spec fn superseded_conf_committed(log: Seq<LLogEntry>, commit: int) -> bool {
        forall |j1: int, j2: int| #![trigger conf_entry(log, j1), conf_entry(log, j2)]
            conf_entry(log, j1) && conf_entry(log, j2) && j1 < j2 ==> commit >= j1
    }

    /// [S8-2, RaftOR] A crash and a restart. The node comes back with the durable
    /// prefix of its log and a saved committed index `new_commit` no larger than
    /// the one it had (the save may lag) and within the durable prefix. Its vote
    /// (`current_term`, `has_voted`, `voted_for`) is durable (K11). The saved
    /// committed index covers every superseded configuration entry of the durable
    /// log (K13: openraft takes the last two membership entries of its log as the
    /// committed and the effective membership on startup; the model asks the saved
    /// committed index to reach the earlier one, which is committed, ConfCommitted).
    ///
    /// As a follower (`!resume`) the node forgets the rest: votes received,
    /// replication progress, the accepted prefix (a follower may keep the part
    /// within its durable log, [B45, M1b]), the sent prefix, the read queue;
    /// its applied configuration is recomputed from the saved committed prefix,
    /// as after an installed snapshot. A leader resumes its term (`resume`:
    /// openraft's leader restore, K7) only when nothing it relied on is lost:
    /// every entry it sent and its committed index lie within the durable prefix,
    /// and the saved committed index is its own; it keeps its read queue, its
    /// applied configuration and its sent prefix, starts its replication progress
    /// afresh, and accepts its whole durable log.
    pub open spec fn LRestart(
        s: LState, s_: LState, c: LConstants, resume: bool, new_commit: int, new_applied: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let dlog = s.log.take(s.durable_len);
        let clog = s.log.take(new_commit);
        &&& 0 <= s.durable_len <= s.log.len()
        &&& 0 <= new_commit <= s.commit_index
        &&& new_commit <= s.durable_len
        // [B45, M1] the applied index the node restarts with (raft-rs: `Config::applied`, with the ConfState stored
        // at apply, B47) may lag the saved committed index; a resuming leader and an eager restart take the commit
        &&& 0 <= new_applied <= new_commit
        &&& ((resume || c.conf_eager) ==> new_applied == new_commit)
        &&& (!c.conf_eager ==> superseded_conf_committed(dlog, new_commit)) // K13; [S9] at commit only (an eager restart takes the last configuration entry of the durable log)
        &&& (resume ==> s.role is Leader && s.sent_len <= s.durable_len && s.commit_index <= s.durable_len
                && new_commit == s.commit_index)
        &&& s_ == (LState {
            current_term: s.current_term,
            role: if resume { LServerRole::Leader } else { LServerRole::Follower },
            has_voted: s.has_voted,
            voted_for: s.voted_for,
            log: dlog,
            commit_index: new_commit,
            votes_granted: if resume { s.votes_granted } else { Set::<int>::empty() },
            // [B45, M1c] a resuming leader starts its replication progress afresh; a follower's is unused (only a
            // leader reads it, and becoming one resets it), so a follower may come back with any (raft-rs keeps
            // the stale one it held: `LStepAside` leaves it)
            match_index: if resume { Map::<u64, u64>::empty() } else { s_.match_index },
            next_index: if resume { Map::<u64, u64>::empty() } else { s_.next_index },
            pending_reads: if resume { s.pending_reads } else { Seq::<LReadReq>::empty() },
            served_ctxs: if resume { s.served_ctxs } else { Set::<int>::empty() },
            // [S9, RaftOR] a resuming leader keeps its configuration unless its active entry was
            // not durable; a follower's is the last configuration entry of the durable log (eager)
            // or of the saved applied prefix (at commit; [B45, M1] the applied index may lag the
            // committed one, and the committed entries beyond it are applied afterwards, by
            // LApplyConfChange, as in a run without a crash)
            config: if resume { conf_after_cut(c, s, s.durable_len).0 } else { prefix_config(c, dlog.take(restart_conf_index(c, dlog, new_applied))).0 },
            outgoing: if resume { conf_after_cut(c, s, s.durable_len).1 } else { prefix_config(c, dlog.take(restart_conf_index(c, dlog, new_applied))).1 },
            conf_index: if resume { conf_after_cut(c, s, s.durable_len).2 } else { restart_conf_index(c, dlog, new_applied) },
            // [S9 §4f] openraft rebuilds its known-committed membership from the last two configuration entries
            // of the durable log (`get_membership`), at either role
            conf_committed: if c.conf_eager { restart_conf_committed(dlog, new_commit) } else { s.conf_committed },
            accepted: s_.accepted,   // [B45, M1b] below
            durable_len: s.durable_len,
            sent_len: if resume { s.sent_len } else { 0int },
        })
        &&& restart_accepted_ok(s, s_, resume)   // [B45, M1b]
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// [B45, M1b] The accepted prefix after a restart. A resuming leader accepts its durable log. A follower accepts
    /// nothing yet, or keeps the accepted prefix it holds within the durable log (raft-rs: a follower restarts with its
    /// stored log, and the match its leader recorded for it stands, so the leader's heartbeats may commit up to it).
    // Refinement-target only (not transpiled).
    pub open spec fn restart_accepted_ok(s: LState, s_: LState, resume: bool) -> bool {
        if resume { s_.accepted == s.durable_len } else {
            s_.accepted == 0 || (s.role is Follower && 0 < s_.accepted <= s.accepted && s_.accepted <= s.durable_len)
        }
    }

    /// Spec helper: the term of the entry at the commit position (0 when
    /// nothing is committed) -- raft-rs `RaftLog::commit_info().1`.
    pub open spec fn commit_term_of(s: LState) -> int {
        if s.commit_index == 0 { 0int } else { s.log[s.commit_index - 1].term }
    }

    /// [A9-2] The voters of the applied configuration: the incoming half and,
    /// in a joint configuration, the outgoing half too (raft-rs `JointConfig`).
    pub open spec fn voters_of(s: LState) -> Set<int> {
        s.config.union(s.outgoing)
    }

    /// Spec helper: the servers that have replicated the log up to `idx`, among
    /// the voters. The leader itself counts (it has the entry), and followers
    /// are tracked via match_index.
    pub open spec fn replicator_set(s: LState, c: LConstants, idx: int) -> Set<int> {
        voters_of(s).filter(|v: int|
            (v == c.my_id && idx <= s.durable_len)   // [S8] the leader counts itself only up to its durable prefix
            || (s.match_index.contains_key(v as u64)
                && s.match_index[v as u64] as int >= idx)
        )
    }

    /// The number of replicators (a transpiler-friendly count; the joint
    /// quorum test itself is `commit_quorum_ok`).
    pub open spec fn replicator_count(s: LState, c: LConstants, idx: int) -> int {
        replicator_set(s, c, idx).len() as int
    }

    // ----------------------------------------------------------------------
    // [A9] Membership: quorums over the applied configuration, the
    // configuration entries of the log, and the two membership actions
    // ----------------------------------------------------------------------

    /// The majority threshold of a configuration: |config| / 2 + 1.
    pub open spec fn majority(config: Set<int>) -> int {
        config.len() as int / 2 + 1
    }

    /// `q` holds a majority of `cfg`.
    pub open spec fn majority_of(q: Set<int>, cfg: Set<int>) -> bool {
        q.intersect(cfg).len() as int >= majority(cfg)
    }

    /// [A9-2] A stable configuration has no outgoing half.
    pub open spec fn stable(outgoing: Set<int>) -> bool {
        outgoing =~= Set::<int>::empty()
    }

    /// [A9-2] `q` is a quorum of the applied configuration `(config, outgoing)`:
    /// a majority of the voters and, in a joint configuration, of the outgoing
    /// half as well (raft-rs `JointConfig::vote_result` / `committed_index`:
    /// both halves must agree; the thesis's C_old,new).
    pub open spec fn quorum_ok(q: Set<int>, config: Set<int>, outgoing: Set<int>) -> bool {
        &&& majority_of(q, config)
        &&& (stable(outgoing) || majority_of(q, outgoing))
    }

    /// The leader may commit `idx`: a quorum of its applied configuration
    /// has replicated it (raft-rs `maximal_committed_index` over
    /// `conf.voters`; the leader counts only while it is a voter).
    pub open spec fn commit_quorum_ok(s: LState, c: LConstants, idx: int) -> bool {
        quorum_ok(replicator_set(s, c, idx), s.config, s.outgoing)
    }

    /// A candidate has the election: the votes it holds form a quorum of its
    /// applied configuration (raft-rs `vote_result` over `conf.voters`; a vote
    /// from a non-voter is recorded but not counted).
    pub open spec fn election_quorum_ok(s: LState) -> bool {
        quorum_ok(s.votes_granted, s.config, s.outgoing)
    }

    /// `election_quorum_ok` after one more vote is counted.
    pub open spec fn election_quorum_after(s: LState, voter: int) -> bool {
        quorum_ok(s.votes_granted.insert(voter), s.config, s.outgoing)
    }

    /// [A9-2] What raft-rs's leader checks before it appends a configuration
    /// entry (`step_leader`, MsgPropose; it turns a refused proposal into an
    /// empty normal entry, `LClientRequest`): a change of the voters or an
    /// entry into joint only from a stable configuration, a leave only from a
    /// joint one.
    pub open spec fn change_legal(config: Set<int>, outgoing: Set<int>, change: LConfChange) -> bool {
        match change {
            LConfChange::NoChange => false,
            LConfChange::LeaveJoint => !stable(outgoing),
            // [S9, RaftOR] any non-empty configuration whose quorums meet the active one's
            LConfChange::SetConfig { incoming, outgoing: new_out } =>
                !(incoming =~= Set::<int>::empty()) && quorums_meet(incoming, new_out, config, outgoing),
            _ => stable(outgoing),
        }
    }

    /// [S9, RaftOR] Every quorum of `(c1, o1)` meets every quorum of `(c2, o2)`.
    pub open spec fn quorums_meet(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>) -> bool {
        forall |q1: Set<int>, q2: Set<int>| #![trigger quorum_ok(q1, c1, o1), quorum_ok(q2, c2, o2)]
            quorum_ok(q1, c1, o1) && quorum_ok(q2, c2, o2) ==> exists |x: int| q1.contains(x) && q2.contains(x)
    }

    /// [S9, RaftOR] Every quorum of `(c1, o1)` is a quorum of `(c2, o2)`: the new
    /// configuration only adds constraints (entering joint consensus, a change that
    /// leaves the voter sets alone, a voter added to an odd-sized set).
    pub open spec fn quorum_refines(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>) -> bool {
        forall |q: Set<int>| #[trigger] quorum_ok(q, c1, o1) ==> quorum_ok(q, c2, o2)
    }

    /// [S9, RaftOR] The active configuration after the log is cut to its first `kept`
    /// entries: unchanged when the active entry survives, otherwise the last configuration
    /// entry of the remaining log, refolded (only the eager discipline gets there: raft-rs
    /// never cuts below its commit index, where its active, applied entry lies).
    pub open spec fn conf_after_cut(c: LConstants, s: LState, kept: int) -> (Set<int>, Set<int>, int) {
        if s.conf_index <= kept || kept >= s.log.len() {   // nothing of the active entry cut away
            (s.config, s.outgoing, s.conf_index)
        } else {
            let k = last_conf_index(s.log.take(kept));
            (prefix_config(c, s.log.take(k)).0, prefix_config(c, s.log.take(k)).1, k)
        }
    }

    /// [S9 §4f, RaftOR] The known-committed configuration entry after the log is cut to `kept`
    /// entries: kept when it survives (the committed entry is never cut: it is in every later
    /// leader's log), else the initialization entry.
    pub open spec fn conf_committed_after_cut(c: LConstants, s: LState, kept: int) -> int {
        if !c.conf_eager || kept >= s.log.len() || s.conf_committed <= kept { s.conf_committed } else { 0int }
    }

    /// [S9 §4f, RaftOR] The known-committed entry after an accepted AppendEntries, before the
    /// commit moves: a placed configuration entry makes the active entry of the kept prefix the
    /// known-committed one (openraft's `MembershipState::append`); otherwise the cut rule.
    pub open spec fn ae_conf_committed_after(
        c: LConstants, s: LState, ae_prev_index: int, ae_entry_term: int, ae_change: LConfChange, ae_has_entry: bool,
    ) -> int {
        let kept = ae_kept(s, ae_prev_index, ae_entry_term, ae_has_entry);
        let placed = ae_has_entry && (ae_prev_index == s.log.len()
            || (ae_prev_index < s.log.len() && s.log[ae_prev_index].term != ae_entry_term));
        if c.conf_eager && placed && !(ae_change is NoChange) {
            conf_after_cut(c, s, kept).2
        } else {
            conf_committed_after_cut(c, s, kept)
        }
    }

    /// [S9 §4f, RaftOR] After a step that may move the commit index: the known-committed entry is
    /// `base`, or, once the commit index reaches the active entry, the active entry (openraft's
    /// `MembershipState::commit`, called when the committed id reaches the effective one).
    pub open spec fn conf_committed_step_ok(c: LConstants, s_: LState, base: int) -> bool {
        ||| s_.conf_committed == base
        ||| (c.conf_eager && s_.commit_index >= s_.conf_index && s_.conf_committed == s_.conf_index)
    }

    /// [S9 §4f, RaftOR] The second-to-last configuration entry of a log (0 when there is at most
    /// one): what a restart reads as the known-committed one.
    pub open spec fn second_last_conf_index(log: Seq<LLogEntry>) -> int {
        let k = last_conf_index(log);
        if k == 0 { 0int } else { last_conf_index(log.take(k - 1)) }
    }

    /// [S9 §4f, widened 2026-10-31] The known-committed configuration entry after an eager restart, as openraft's
    /// `get_membership` rebuilds it: the durable log's last configuration entry when it lies within the saved
    /// committed prefix (it is applied), else the one before it. The first form took the one before it always,
    /// which openraft does only while the last entry is above the applied prefix.
    pub open spec fn restart_conf_committed(dlog: Seq<LLogEntry>, new_commit: int) -> int {
        if last_conf_index(dlog) <= new_commit { last_conf_index(dlog) } else { second_last_conf_index(dlog) }
    }

    /// [S9, RaftOR] The active configuration entry after a follower's restart: the last
    /// configuration entry of the durable log (eager) or of the saved committed prefix.
    pub open spec fn restart_conf_index(c: LConstants, dlog: Seq<LLogEntry>, new_commit: int) -> int {
        if c.conf_eager { last_conf_index(dlog) } else { last_conf_index(dlog.take(new_commit)) }
    }

    /// [S9, RaftOR] The configuration has been loaded (LLoadConfig).
    pub open spec fn conf_loaded(s: LState) -> bool {
        s.conf_index > 0 || s.config != Set::<int>::empty()
    }

    /// [S9, RaftOR] The active configuration after an accepted AppendEntries: the cut rule on
    /// the kept prefix, then, in the eager discipline, the configuration entry the step places
    /// in the log becomes active at once (openraft's follower switches when it appends).
    pub open spec fn ae_conf_after(
        c: LConstants, s: LState, ae_prev_index: int, ae_entry_term: int, ae_change: LConfChange, ae_has_entry: bool,
    ) -> (Set<int>, Set<int>, int) {
        let base = conf_after_cut(c, s, ae_kept(s, ae_prev_index, ae_entry_term, ae_has_entry));
        let placed = ae_has_entry && (ae_prev_index == s.log.len()
            || (ae_prev_index < s.log.len() && s.log[ae_prev_index].term != ae_entry_term));
        if c.conf_eager && placed && !(ae_change is NoChange) {
            (config_after(base.0, base.1, ae_change), outgoing_after(base.0, base.1, ae_change), ae_prev_index + 1)
        } else {
            base
        }
    }

    /// [S9, RaftOR] The length of the prefix of the follower's log an accepted
    /// AppendEntries keeps (`ae_log_after`): the whole log, or `prev` on a conflict.
    pub open spec fn ae_kept(s: LState, ae_prev_index: int, ae_entry_term: int, ae_has_entry: bool) -> int {
        if ae_has_entry && ae_prev_index < s.log.len() && s.log[ae_prev_index].term != ae_entry_term {
            ae_prev_index
        } else {
            s.log.len() as int
        }
    }

    /// [A9-2] What raft-rs's `Changer` accepts when the entry is applied
    /// (`check_invariants`): on top of `change_legal`, never down to no
    /// voters, and a joint entry from a non-empty configuration with disjoint
    /// adds and removes. An entry it refuses leaves the configuration as it
    /// is (raft-rs returns the error to the host; a host under the certificate
    /// never applies such an entry, `apply_pre`).
    /// [S9, RaftOR] A whole configuration (`SetConfig`) applies as it is: openraft's
    /// follower installs a membership entry unchecked. Its legality is the leader's
    /// proposal guard (`change_legal`), carried by the logs as an invariant (LegalOk).
    pub open spec fn change_applies(config: Set<int>, outgoing: Set<int>, change: LConfChange) -> bool {
        match change {
            LConfChange::SetConfig { incoming, outgoing: new_out } => true,
            _ => {
                &&& change_legal(config, outgoing, change)
                &&& match change {
                    LConfChange::RemoveVoter { node } => !(config.remove(node) =~= Set::<int>::empty()),
                    LConfChange::EnterJoint { adds, removes } => {
                        &&& !(config =~= Set::<int>::empty())
                        &&& adds.disjoint(removes)
                        &&& !(config.difference(removes).union(adds) =~= Set::<int>::empty())
                    },
                    _ => true,
                }
            },
        }
    }

    /// [A9-2] The nodes a change names are servers of the cluster.
    pub open spec fn change_in_universe(c: LConstants, change: LConfChange) -> bool {
        match change {
            LConfChange::AddVoter { node } => c.servers.contains(node),
            LConfChange::EnterJoint { adds, removes } => adds.subset_of(c.servers),
            LConfChange::SetConfig { incoming, outgoing } => incoming.subset_of(c.servers) && outgoing.subset_of(c.servers),
            _ => true,
        }
    }

    /// The voters after one change is applied (raft-rs `Changer`; a change the
    /// changer refuses leaves the configuration as it is, so the function is
    /// total).
    pub open spec fn config_after(config: Set<int>, outgoing: Set<int>, change: LConfChange) -> Set<int> {
        if !change_applies(config, outgoing, change) {
            config
        } else {
            match change {
                LConfChange::NoChange => config,
                LConfChange::AddVoter { node } => config.insert(node),
                LConfChange::RemoveVoter { node } => config.remove(node),
                LConfChange::EnterJoint { adds, removes } => config.difference(removes).union(adds),
                LConfChange::LeaveJoint => config,
                LConfChange::SetConfig { incoming, outgoing: new_out } => incoming,
            }
        }
    }

    /// [A9-2] The outgoing half after one change: entering joint keeps the old
    /// voters as the outgoing half, leaving drops it.
    pub open spec fn outgoing_after(config: Set<int>, outgoing: Set<int>, change: LConfChange) -> Set<int> {
        if !change_applies(config, outgoing, change) {
            outgoing
        } else {
            match change {
                LConfChange::EnterJoint { adds, removes } => config,
                LConfChange::LeaveJoint => Set::<int>::empty(),
                LConfChange::SetConfig { incoming, outgoing: new_out } => new_out,
                _ => outgoing,
            }
        }
    }

    /// A configuration entry sits at index `i` (1-based) of the log.
    pub open spec fn conf_entry_at(s: LState, i: int) -> bool {
        1 <= i <= s.log.len() && !(s.log[i - 1].change is NoChange)
    }

    /// The leader's log has a committed entry of its current term.
    pub open spec fn committed_at_current_term_of(s: LState) -> bool {
        s.commit_index > 0 && s.log[s.commit_index - 1].term == s.current_term
    }

    // ----------------------------------------------------------------------
    // u64 bookkeeping (match_index / next_index are Map<u64, u64>; goes away with the int/u64 alignment)
    // ----------------------------------------------------------------------

    /// Helper: increment a u64 by 1 in spec mode, staying in u64
    pub open spec fn u64_inc(x: u64) -> u64 { (x + 1) as u64 }

    /// Helper: decrement a u64 by 1 in spec mode, staying in u64
    pub open spec fn u64_dec(x: u64) -> u64 { (x - 1) as u64 }

}
