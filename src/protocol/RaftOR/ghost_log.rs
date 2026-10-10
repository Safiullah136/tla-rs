//! Ghost-log machinery for log-based refinement.
//!
//! See docs/ghost-log/method/design.md. This module is the log layer:
//!
//!   Entry / replay     recover the abstract state from the log
//!   segmentation       Close entries partition the log into action segments
//!   refines            every closed segment is one atomic LNextAtomic step
//!
//! Deliberately standalone: depends only on the Raft spec types and the
//! atomic action predicates (raft.rs / raft_refinement.rs), never on the
//! transpiler or generated code, so the same shape can later be lifted out
//! for non-tla-rs implementations (roadmap "framework risk" clause).
//!
//! Everything here is ghost; nothing is emitted into executable code.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::raft_composite::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;

verus! {

// ---------------------------------------------------------------
// Log entries
// ---------------------------------------------------------------

/// Which protocol-state field a `Set` entry writes.
pub enum LogField {
    CurrentTerm,
    Role,
    HasVoted,
    VotedFor,
    RaftLog,
    CommitIndex,
    VotesGranted,
    MatchIndex,
    NextIndex,
    /// [A8] the leader's read queue and retired contexts
    PendingReads,
    ServedCtxs,
    /// [A9] the applied configuration and the index it came from
    Config,
    ConfIndex,
    /// [A9-2] the outgoing half of a joint configuration
    Outgoing,
    /// [S9 §4f, RaftOR] the configuration entry known committed by the leader discipline
    ConfCommitted,
    /// [S6, RaftOR] the accepted prefix
    Accepted,
    /// [S8, RaftOR] the durable prefix and the sent prefix
    DurableLen,
    SentLen,
}

/// The concrete new value carried by a `Set` entry. A `Set` records the
/// field's complete new value, so `replay` is pure definition unfolding
/// and never has to reconstruct a value from a delta.
pub enum LogValue {
    VInt(int),
    VBool(bool),
    VRole(LServerRole),
    VLog(Seq<LLogEntry>),
    VIntSet(Set<int>),
    VU64Map(Map<u64, u64>),
    /// [A8] a read queue
    VReads(Seq<LReadReq>),
}

/// Names the atomic action a `Close` entry claims for its segment, carrying
/// the action's parameters as the witness for the LNextAtomic disjunct.
///
/// Two layers of guarantee: refinement alone would hold for ANY parameter
/// values that satisfy the action predicate (the existential only needs
/// some witness), but contract ① (`wf` / `label_compatible`) additionally
/// pins message-derived parameters to the group's `Recv` payload, so a
/// label cannot claim parameters its trigger never carried.
#[allow(inconsistent_fields)]
pub enum ActionLabel {
    Timeout,
    StepDown { new_term: int },
    GrantVote {
        candidate_term: int,
        candidate_last_log_term: int,
        candidate_last_log_index: int,
        candidate_id: int,
    },
    ReceiveVoteGranted { vote_term: int, vote_granted: bool, voter: int },
    BecomeLeader,
    ClientRequest { value: int },
    HandleAppendResponse {
        resp_term: int,
        resp_success: bool,
        resp_match_index: int,
        resp_follower: int,
        follower: u64,
        new_match_index: u64,
    },
    AdvanceCommitIndex { new_commit_index: int },
    /// Stage-2 Phase 0 hardening: rejecting an AppendEntries is an atomic
    /// action that sends the failure response.
    RejectAppendEntries {
        ae_term: int,
        ae_prev_index: int,
        ae_prev_term: int,
        ae_has_entry: bool,
        ae_read_ctx: int,
        reply_ctx: int,
    },
    /// A0.5 closability hardening: refusing a vote sends the refusal.
    RejectVote {
        candidate_term: int,
        candidate_last_log_term: int,
        candidate_last_log_index: int,
        candidate_id: int,
    },
    /// A candidate or a leader steps aside at the same term (A0.5's
    /// LoseElection and A7-4's Abdicate, one action since 2026-09-25).
    StepAside,
    /// Round 3 (H7): the leader send -- entry of any term, carried commit up
    /// to the leader's, no bookkeeping change (probe state, heartbeats).
    SendAppendEntries {
        follower: int,
        entry_term: int,
        entry_value: int,
        entry_change: LConfChange,
        prev_log_index: int,
        prev_log_term: int,
        has_entry: bool,
        leader_commit: int,
        read_ctx: int,
    },
    /// Round 3 (H1/H2/H7): the follower accept -- duplicate kept,
    /// conflicting tail truncated, entry recorded with its own term.
    FollowerAppendEntries {
        ae_term: int,
        ae_leader: int,
        ae_prev_index: int,
        ae_prev_term: int,
        ae_entry_term: int,
        ae_value: int,
        ae_change: LConfChange,
        ae_has_entry: bool,
        ae_leader_commit: int,
    },
    /// A heartbeat: entry-less AppendEntries at prev 0, commit moved within
    /// the accepted prefix (follower_commit_ok); the answer echoes the
    /// heartbeat's read context.
    FollowerHeartbeat { ae_term: int, ae_leader_commit: int, ae_read_ctx: int },
    /// Round 3 (H4): success answer for a prev position already committed.
    FollowerStaleAppend { ae_term: int, ae_prev_index: int },
    /// A commit position shared (spontaneous, one broadcast packet: what a
    /// vote request or refusal carries beside the vote, and all a pre-vote
    /// message carries) and one learned (bound to the CommitInfo or read
    /// answer that named it).
    ShareCommit { commit: int, commit_term: int },
    LearnCommit { info_term: int, commit: int, commit_term: int },
    /// [A8] ReadIndex: the request (raft-rs MsgReadIndex, a local or forwarded
    /// message the model does not see: its parameters are pinned by the
    /// coupling) and the leader's count of an echo (bound to the
    /// AppendResponse carrying it). The probe rides a SendAppendEntries, the
    /// echo a FollowerHeartbeat (2026-09-25).
    ReadRequest { ctx: int, read_index: int, has_origin: bool, origin: int },
    ReadRecvAck { ack_term: int, ctx: int, voter: int, lo: int },
    /// [S8, RaftOR] storage flushed the log up to `new_len`
    Flush { new_len: int },
    /// [S8-2, RaftOR] a crash and a restart with the saved committed index; a
    /// leader may resume its term
    Restart { resume: bool, new_commit: int },
    /// The leader answers the reads up to `ctx` (a quorum of its current
    /// configuration acknowledged it): spontaneous, right after the count, the
    /// request (a single server) or the configuration change that made it so.
    ReadAnswer { ctx: int },
    /// [A13] The addressee of a read answer takes it: no state change (bound to
    /// the ReadIndexResp received).
    TakeReadAnswer,
    /// [A9] membership: the initial configuration is loaded (raft-rs
    /// `Raft::new`), the leader proposes one change, the host applies the
    /// next committed change. All spontaneous.
    LoadConfig,
    ProposeConfChange { change: LConfChange },
    ApplyConfChange { conf_index: int },
    // [A10] snapshots: the leader's send (routed to its follower), the
    // follower's install (bound to the Snapshot payload it received)
    SendSnapshot { follower: int, snap_index: int },
    InstallSnapshot { term: int, index: int, snap_term: int, prefix: Seq<LLogEntry> },
    /// A0.5: reject handling with a hint-directed backtrack target.
    HandleAppendReject {
        resp_term: int,
        resp_success: bool,
        resp_match_index: int,
        resp_follower: int,
        follower: u64,
        new_next_index: u64,
    },
}

/// One ghost-log entry. Control logic never enters the log: guards are
/// discharged from path conditions at the code site, not recorded.
pub enum Entry {
    /// A message was received; opens a message-triggered group and
    /// provides the action parameters (binding checked by contract ①).
    /// The first field is the sender's server index (A4: what the
    /// distributed model's packet `src` is; the responses of the group are
    /// routed back to it, see `routed`).
    Recv(int, LRaftMessage),
    /// A spontaneous trigger (timer, client input, leader-driven push);
    /// opens a group with no message payload.
    Tick,
    /// One write to protocol state, recording the complete new value.
    Set(LogField, LogValue),
    /// A message was sent. The first field is the destination server index
    /// (A4: the packet `dst`); a broadcast (LTimeout's RequestVote) records
    /// one `Send`, copies may go to every server (`dst_ok` lets it be any).
    Send(int, LRaftMessage),
    /// Closes the current segment, claiming it is one atomic action.
    Close(ActionLabel),
}

// ---------------------------------------------------------------
// Replay
// ---------------------------------------------------------------

/// The unique initial state; satisfies LInit (lemma_init_state_satisfies_linit).
pub open spec fn init_state() -> LState {
    LState {
        current_term: 0int,
        role: LServerRole::Follower,
        has_voted: false,
        voted_for: 0int,
        log: Seq::<LLogEntry>::empty(),
        commit_index: 0int,
        votes_granted: Set::<int>::empty(),
        match_index: Map::<u64, u64>::empty(),
        next_index: Map::<u64, u64>::empty(),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        config: Set::<int>::empty(),
        outgoing: Set::<int>::empty(),
        conf_index: 0int,
        conf_committed: 0int,
        accepted: 0int,
        durable_len: 0int,
        sent_len: 0int,
    }
}

/// Apply one `Set` to the abstract state. A type-mismatched (field, value)
/// pair is a no-op; well-formedness (contract ①) will rule those out, and
/// treating them as stutter keeps replay total.
pub open spec fn apply_set(s: LState, f: LogField, v: LogValue) -> LState {
    match (f, v) {
        (LogField::CurrentTerm, LogValue::VInt(t)) => LState { current_term: t, ..s },
        (LogField::Role, LogValue::VRole(r)) => LState { role: r, ..s },
        (LogField::HasVoted, LogValue::VBool(b)) => LState { has_voted: b, ..s },
        (LogField::VotedFor, LogValue::VInt(id)) => LState { voted_for: id, ..s },
        (LogField::RaftLog, LogValue::VLog(entries)) => LState { log: entries, ..s },
        (LogField::CommitIndex, LogValue::VInt(ci)) => LState { commit_index: ci, ..s },
        (LogField::VotesGranted, LogValue::VIntSet(vs)) => LState { votes_granted: vs, ..s },
        (LogField::MatchIndex, LogValue::VU64Map(m)) => LState { match_index: m, ..s },
        (LogField::NextIndex, LogValue::VU64Map(m)) => LState { next_index: m, ..s },
        (LogField::PendingReads, LogValue::VReads(r)) => LState { pending_reads: r, ..s },
        (LogField::ServedCtxs, LogValue::VIntSet(cs)) => LState { served_ctxs: cs, ..s },
        (LogField::Config, LogValue::VIntSet(cfg)) => LState { config: cfg, ..s },
        (LogField::ConfIndex, LogValue::VInt(i)) => LState { conf_index: i, ..s },
        (LogField::ConfCommitted, LogValue::VInt(i)) => LState { conf_committed: i, ..s },
        (LogField::Outgoing, LogValue::VIntSet(o)) => LState { outgoing: o, ..s },
        (LogField::Accepted, LogValue::VInt(a)) => LState { accepted: a, ..s },
        (LogField::DurableLen, LogValue::VInt(d)) => LState { durable_len: d, ..s },
        (LogField::SentLen, LogValue::VInt(n)) => LState { sent_len: n, ..s },
        _ => s,
    }
}

/// Fold the log into the abstract state. Only `Set` entries change state.
pub open spec fn replay(log: Seq<Entry>) -> LState
    decreases log.len(),
{
    if log.len() == 0 {
        init_state()
    } else {
        let s = replay(log.drop_last());
        match log.last() {
            Entry::Set(f, v) => apply_set(s, f, v),
            _ => s,
        }
    }
}

// ---------------------------------------------------------------
// Segmentation
// ---------------------------------------------------------------

pub open spec fn is_close(e: Entry) -> bool {
    e is Close
}

pub open spec fn close_label(e: Entry) -> ActionLabel {
    match e {
        Entry::Close(l) => l,
        _ => arbitrary(),
    }
}

/// `b` is a segment boundary: the log start, or just after a `Close`.
pub open spec fn is_boundary(log: Seq<Entry>, b: int) -> bool {
    ||| b == 0
    ||| (0 < b <= log.len() && is_close(log[b - 1]))
}

/// `(i, j)` delimit one closed segment: `i` is a boundary, `log[j-1]` is the
/// segment's `Close`, and no `Close` sits strictly between them.
pub open spec fn adjacent_boundaries(log: Seq<Entry>, i: int, j: int) -> bool {
    &&& is_boundary(log, i)
    &&& i < j <= log.len()
    &&& is_close(log[j - 1])
    &&& forall|k: int| i <= k < j - 1 ==> !is_close(#[trigger] log[k])
}

/// Position just after the last `Close` (0 if none): the frontier of the
/// closed prefix. Entries at or after it belong to the open segment.
pub open spec fn last_boundary(log: Seq<Entry>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0int
    } else if is_close(log.last()) {
        log.len() as int
    } else {
        last_boundary(log.drop_last())
    }
}

/// The messages sent in log positions `[lo, hi)`, in order.
pub open spec fn sends_between(log: Seq<Entry>, lo: int, hi: int) -> Seq<LRaftMessage>
    decreases hi - lo,
{
    if lo >= hi {
        Seq::<LRaftMessage>::empty()
    } else {
        let rest = sends_between(log, lo, hi - 1);
        match log[hi - 1] {
            Entry::Send(_, m) => rest.push(m),
            _ => rest,
        }
    }
}

// ---------------------------------------------------------------
// Refinement
// ---------------------------------------------------------------

/// The labelled atomic action holds between `s` and `s_` with output `sent`.
/// The label is the witness selecting the LNextAtomic disjunct; guard,
/// update and sent obligations are exactly the spec predicate's conjuncts.
pub open spec fn action_holds(
    label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>,
) -> bool {
    match label {
        // [A9] the election guards travel with the label (LNextAtomic repeats them)
        ActionLabel::Timeout => LTimeout(s, s_, c, s_.current_term, sent) && timeout_ok(s, c),
        ActionLabel::StepDown { new_term } => LStepDown(s, s_, c, new_term, sent),
        ActionLabel::GrantVote {
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
        } => LGrantVote(
            s, s_, c,
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
            sent,
        ) && candidate_log_ok(s, candidate_last_log_term, candidate_last_log_index),
        ActionLabel::ReceiveVoteGranted { vote_term, vote_granted, voter } =>
            LReceiveVoteGranted(s, s_, c, vote_term, vote_granted, voter, sent)
            && vote_term == s.current_term,
        ActionLabel::BecomeLeader => LBecomeLeader(s, s_, c, sent),
        ActionLabel::ClientRequest { value } => LClientRequest(s, s_, c, value, sent),
        // Round 3 (H8): a success response is only counted at the leader's
        // current term (raft-rs drops lower-term messages; with truncation a
        // stale match is unsafe).
        ActionLabel::HandleAppendResponse {
            resp_term, resp_success, resp_match_index, resp_follower, follower, new_match_index,
        } => LHandleAppendResponse(
            s, s_, c,
            resp_term, resp_success, resp_match_index, resp_follower, follower, new_match_index,
            sent,
        ) && follower as int == resp_follower && new_match_index as int == resp_match_index
          && resp_term == s.current_term,
        ActionLabel::AdvanceCommitIndex { new_commit_index } =>
            LAdvanceCommitIndex(s, s_, c, new_commit_index, sent),
        ActionLabel::RejectAppendEntries { ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx } =>
            LRejectAppendEntries(s, s_, c, ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx, sent),
        ActionLabel::RejectVote {
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
        } => LRejectVote(
            s, s_, c,
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
            sent,
        ),
        ActionLabel::StepAside => LStepAside(s, s_, c, sent),
        ActionLabel::HandleAppendReject {
            resp_term, resp_success, resp_match_index, resp_follower, follower, new_next_index,
        } => LHandleAppendReject(
            s, s_, c, resp_term, resp_success, resp_match_index, resp_follower,
            follower, new_next_index, sent,
        ) && follower as int == resp_follower,
        ActionLabel::SendAppendEntries {
            follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry,
            leader_commit, read_ctx,
        } => LSendAppendEntries(s, s_, c, follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx, sent),
        ActionLabel::FollowerAppendEntries {
            ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change,
            ae_has_entry, ae_leader_commit,
        } => LFollowerAppendEntries(s, s_, c, ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change, ae_has_entry, ae_leader_commit, sent),
        ActionLabel::FollowerHeartbeat { ae_term, ae_leader_commit, ae_read_ctx } =>
            LFollowerHeartbeat(s, s_, c, ae_term, ae_leader_commit, ae_read_ctx, sent),
        ActionLabel::FollowerStaleAppend { ae_term, ae_prev_index } =>
            LFollowerStaleAppend(s, s_, c, ae_term, ae_prev_index, sent),
        ActionLabel::ShareCommit { commit, commit_term } => LShareCommit(s, s_, c, commit, commit_term, sent),
        ActionLabel::LearnCommit { info_term, commit, commit_term } =>
            LLearnCommit(s, s_, c, info_term, commit, commit_term, sent),
        ActionLabel::ReadRequest { ctx, read_index, has_origin, origin } =>
            LReadRequest(s, s_, c, ctx, read_index, has_origin, origin, sent),
        ActionLabel::ReadRecvAck { ack_term, ctx, voter, lo } => LReadRecvAck(s, s_, c, ack_term, ctx, voter, lo, sent),
        ActionLabel::ReadAnswer { ctx } => LReadAnswer(s, s_, c, ctx, sent),
        ActionLabel::Flush { new_len } => LFlush(s, s_, c, new_len, sent),   // [S8]
        ActionLabel::Restart { resume, new_commit } => LRestart(s, s_, c, resume, new_commit, sent),   // [S8-2]
        ActionLabel::TakeReadAnswer => LTakeReadAnswer(s, s_, c, sent),
        ActionLabel::LoadConfig => LLoadConfig(s, s_, c, sent),
        ActionLabel::ProposeConfChange { change } => LProposeConfChange(s, s_, c, change, sent),
        ActionLabel::ApplyConfChange { conf_index } => LApplyConfChange(s, s_, c, conf_index, sent),
        ActionLabel::SendSnapshot { follower, snap_index } => LSendSnapshot(s, s_, c, follower, snap_index, sent),
        ActionLabel::InstallSnapshot { term, index, snap_term, prefix } =>
            LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, sent),
    }
}

/// The closed segment `(i, j)` is one atomic step of the spec.
pub open spec fn segment_refines(log: Seq<Entry>, i: int, j: int, c: LConstants) -> bool {
    action_holds(
        close_label(log[j - 1]),
        replay(log.take(i)),
        replay(log.take(j)),
        c,
        sends_between(log, i, j),
    )
}

/// Every closed segment of the log is one atomic step. The base state is
/// `init_state()` by construction, so no separate LInit conjunct is needed.
pub open spec fn refines(log: Seq<Entry>, c: LConstants) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries(log, i, j) ==> segment_refines(log, i, j, c)
}

/// The log-side half of the implementation invariant: only the closed
/// prefix is required to refine; the open segment is unconstrained.
/// (The other half, coupling alpha(self) == replay(log), lives with the
/// implementation struct.)
pub open spec fn log_inv(log: Seq<Entry>, c: LConstants) -> bool {
    refines(log.take(last_boundary(log)), c)
}

/// The open segment contains no state writes: the replayed state at the
/// closed frontier equals the replayed state of the whole log. Handlers
/// require/ensure this at their boundaries so that the next segment's
/// start state is the state the previous close left behind; it is
/// deliberately broken mid-action (that is what an open segment is for)
/// and re-established by `Close`.
pub open spec fn no_open_writes(log: Seq<Entry>) -> bool {
    replay(log.take(last_boundary(log))) == replay(log)
}

/// The open segment has sent nothing yet. Without this, a `Send` dangling
/// from an earlier call would be attributed to the next segment that
/// closes, corrupting its `sent_packets` obligation. Same boundary
/// discipline as `no_open_writes`.
pub open spec fn no_open_sends(log: Seq<Entry>) -> bool {
    sends_between(log, last_boundary(log), log.len() as int)
        == Seq::<LRaftMessage>::empty()
}

/// Everything is closed: no open segment at all. The handler-boundary
/// discipline of contract ①: a top-level handler receives a fully closed
/// log and returns a fully closed log (no-op paths roll their group
/// opener back). Implies no_open_writes and no_open_sends. Deliberately
/// stronger than needed for refinement alone; Ready-style deferred-effect
/// implementations would have to relax it (explicitly deferred).
pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    last_boundary(log) == log.len()
}

// ---------------------------------------------------------------
// Contract ① : well-formedness
// ---------------------------------------------------------------

/// Group openers: the entries that start a trigger group.
pub open spec fn is_opener(e: Entry) -> bool {
    e is Recv || e is Tick
}

/// Every Raft message carries a term.
pub open spec fn msg_term(m: LRaftMessage) -> int {
    match m {
        LRaftMessage::RequestVote { term, .. } => term,
        LRaftMessage::VoteResponse { term, .. } => term,
        LRaftMessage::AppendEntries { term, .. } => term,
        LRaftMessage::AppendResponse { term, .. } => term,
        LRaftMessage::CommitInfo { term, .. } => term,
        LRaftMessage::ReadIndexResp { term, .. } => term,
        LRaftMessage::Snapshot { term, .. } => term,
    }
}

/// The trigger of the group that position `upto` belongs to: the nearest
/// opener strictly before `upto`. None if there is no opener yet.
pub open spec fn group_trigger(log: Seq<Entry>, upto: int) -> Option<Entry>
    recommends upto <= log.len(),
    decreases upto,
{
    if upto <= 0 {
        Option::<Entry>::None
    } else if is_opener(log[upto - 1]) {
        Option::Some(log[upto - 1])
    } else {
        group_trigger(log, upto - 1)
    }
}

/// [A13] The receipt of a read answer (raft-rs `MsgReadIndexResp`): the one trigger a
/// spontaneous action may not close, so that a received answer's segment is a receive
/// in the composition's sense (`compose_bridge::theorem_read_output`).
pub open spec fn read_answer_trigger(t: Entry) -> bool {
    t is Recv && t->Recv_1 is ReadIndexResp
}

/// Contract ① binding: which action labels a given trigger can justify,
/// and how the label's parameters must match the trigger's payload.
/// This is what makes label parameters witnesses instead of fabrications:
/// a `GrantVote` can only be claimed inside a group opened by the
/// RequestVote message carrying exactly those parameters.
pub open spec fn label_compatible(label: ActionLabel, trigger: Option<Entry>) -> bool {
    match trigger {
        Option::None => false,
        Option::Some(t) => match label {
            // Spontaneous actions. A timeout is timer-driven. The other
            // spontaneous actions have no message-derived parameters (their
            // values are pinned by the coupling), and raft-rs performs them
            // inside message groups too -- a leader appends its no-op entry
            // and broadcasts on election, pushes and commits on an
            // AppendResponse (round 3, H6) -- so any trigger justifies them,
            // [A13] but a read answer's receipt: that group is a receive
            // (`LearnCommit`, `TakeReadAnswer`, `StepDown` close it).
            ActionLabel::Timeout => t is Tick,
            // a share is spontaneous: raft-rs attaches the position to a vote
            // request (a Tick group) or to a refusal (the request's group)
            ActionLabel::ShareCommit { .. } => !read_answer_trigger(t),
            ActionLabel::ClientRequest { .. } => !read_answer_trigger(t),
            ActionLabel::SendAppendEntries { .. } => !read_answer_trigger(t),
            ActionLabel::AdvanceCommitIndex { .. } => !read_answer_trigger(t),
            // [A8] a read request is a local or forwarded message the model does
            // not see (like a client request); the probe rides an append
            ActionLabel::ReadRequest { .. } => !read_answer_trigger(t),
            ActionLabel::ReadAnswer { .. } => !read_answer_trigger(t),
            // [S8] a flush is spontaneous (a storage completion the model does not see)
            ActionLabel::Flush { .. } => !read_answer_trigger(t),
            // [S8-2] a restart is spontaneous too
            ActionLabel::Restart { .. } => !read_answer_trigger(t),
            // [A9] the three membership actions are spontaneous: a load at
            // construction, a proposal (a local message the model does not
            // see), an apply by the host
            ActionLabel::LoadConfig => !read_answer_trigger(t),
            ActionLabel::ProposeConfChange { .. } => !read_answer_trigger(t),
            ActionLabel::ApplyConfChange { .. } => !read_answer_trigger(t),
            // [A10] a leader's snapshot send is spontaneous (raft-rs sends one in
            // place of an append); an install is bound to the Snapshot received
            ActionLabel::SendSnapshot { .. } => !read_answer_trigger(t),
            ActionLabel::InstallSnapshot { term, index, snap_term, prefix } => match t {
                Entry::Recv(_, LRaftMessage::Snapshot { term: t2, index: i2, snap_term: st2, prefix: p2 }) =>
                    term == t2 && index == i2 && snap_term == st2 && prefix == p2,
                _ => false,
            },
            // [A13] a read answer taken is bound to the answer received
            ActionLabel::TakeReadAnswer => match t {
                Entry::Recv(_, LRaftMessage::ReadIndexResp { .. }) => true,
                _ => false,
            },
            // the echo rides the AppendResponse (a heartbeat's answer)
            ActionLabel::ReadRecvAck { ack_term, ctx, voter, .. } => match t {
                Entry::Recv(_, LRaftMessage::AppendResponse { term, follower: v2, read_ctx: c2, .. }) =>
                    ack_term == term && ctx == c2 && voter == v2 && c2 != 0,
                _ => false,
            },
            // Message-triggered actions: parameters bound to the payload.
            ActionLabel::StepDown { new_term } => match t {
                Entry::Recv(_, m) => msg_term(m) == new_term,
                _ => false,
            },
            ActionLabel::GrantVote {
                candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
            } => match t {
                Entry::Recv(_, LRaftMessage::RequestVote {
                    term, candidate, last_log_index, last_log_term, ..
                }) => {
                    &&& candidate_term == term
                    &&& candidate_id == candidate
                    &&& candidate_last_log_index == last_log_index
                    &&& candidate_last_log_term == last_log_term
                },
                _ => false,
            },
            ActionLabel::ReceiveVoteGranted { vote_term, vote_granted, voter } => match t {
                Entry::Recv(_, LRaftMessage::VoteResponse { term, granted, voter: v, .. }) => {
                    &&& vote_term == term
                    &&& vote_granted == granted
                    &&& voter == v
                },
                _ => false,
            },
            // A3: a single-node cluster wins its election inside the Tick
            // group of its own timeout (raft-rs `campaign` -> `poll` -> Won),
            // and abdication follows the same tally. Neither carries a
            // parameter, so any trigger justifies them.
            ActionLabel::BecomeLeader => !read_answer_trigger(t),
            ActionLabel::FollowerAppendEntries {
                ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change,
                ae_has_entry, ae_leader_commit,
            } => match t {
                Entry::Recv(_, LRaftMessage::AppendEntries {
                    term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry,
                    leader_commit, ..
                }) => {
                    &&& ae_term == term
                    &&& ae_leader == leader
                    &&& ae_prev_index == prev_index
                    &&& ae_prev_term == prev_term
                    &&& ae_entry_term == entry_term
                    &&& ae_value == value
                    &&& ae_change == entry_change
                    &&& ae_has_entry == has_entry
                    &&& ae_leader_commit == leader_commit
                },
                _ => false,
            },
            ActionLabel::FollowerHeartbeat { ae_term, ae_leader_commit, ae_read_ctx } => match t {
                Entry::Recv(_, LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, read_ctx, .. }) => {
                    &&& ae_term == term
                    &&& !has_entry
                    &&& prev_index == 0
                    &&& ae_leader_commit == leader_commit
                    &&& ae_read_ctx == read_ctx
                },
                _ => false,
            },
            ActionLabel::FollowerStaleAppend { ae_term, ae_prev_index } => match t {
                Entry::Recv(_, LRaftMessage::AppendEntries { term, prev_index, .. }) => {
                    &&& ae_term == term
                    &&& ae_prev_index == prev_index
                },
                _ => false,
            },
            // The position comes from a CommitInfo, or from a read answer
            // (raft-rs step_follower: maybe_commit(m.index, m.term)).
            ActionLabel::LearnCommit { info_term, commit, commit_term } => match t {
                Entry::Recv(_, LRaftMessage::CommitInfo { term, commit: cm, commit_term: ct }) => {
                    &&& info_term == term
                    &&& commit == cm
                    &&& commit_term == ct
                },
                Entry::Recv(_, LRaftMessage::ReadIndexResp { term, index, .. }) => {
                    &&& info_term == term
                    &&& commit == index
                    &&& commit_term == term
                },
                _ => false,
            },
            ActionLabel::HandleAppendResponse {
                resp_term, resp_success, resp_match_index, resp_follower, ..
            } => match t {
                Entry::Recv(_, LRaftMessage::AppendResponse { term, success, match_index, follower, .. }) => {
                    &&& resp_term == term
                    &&& resp_success == success
                    &&& resp_match_index == match_index
                    &&& resp_follower == follower
                },
                _ => false,
            },
            ActionLabel::RejectAppendEntries {
                ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, ..
            } => match t {
                Entry::Recv(_, LRaftMessage::AppendEntries {
                    term, prev_index, prev_term, has_entry, read_ctx, ..
                }) => {
                    &&& ae_term == term
                    &&& ae_prev_index == prev_index
                    &&& ae_prev_term == prev_term
                    &&& ae_read_ctx == read_ctx
                    &&& ae_has_entry == has_entry
                },
                _ => false,
            },
            ActionLabel::RejectVote {
                candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
            } => match t {
                Entry::Recv(_, LRaftMessage::RequestVote {
                    term, candidate, last_log_index, last_log_term, ..
                }) => {
                    &&& candidate_term == term
                    &&& candidate_id == candidate
                    &&& candidate_last_log_index == last_log_index
                    &&& candidate_last_log_term == last_log_term
                },
                _ => false,
            },
            ActionLabel::StepAside => !read_answer_trigger(t),
            ActionLabel::HandleAppendReject {
                resp_term, resp_success, resp_match_index, resp_follower, ..
            } => match t {
                Entry::Recv(_, LRaftMessage::AppendResponse { term, success, match_index, follower, .. }) => {
                    &&& resp_term == term
                    &&& resp_success == success
                    &&& resp_match_index == match_index
                    &&& resp_follower == follower
                },
                _ => false,
            },
        },
    }
}

/// Contract ① as a log predicate:
///   W1 -- openers appear only at segment boundaries (a trigger cannot
///         fire in the middle of an action);
///   W2 -- every Close is justified by its group's trigger, with the
///         label's parameters bound to the trigger's payload.
pub open spec fn wf(log: Seq<Entry>) -> bool {
    &&& forall|k: int|
            0 <= k < log.len() && is_opener(#[trigger] log[k]) ==> is_boundary(log, k)
    &&& forall|k: int|
            0 <= k < log.len() && is_close(#[trigger] log[k]) ==>
                label_compatible(close_label(log[k]), group_trigger(log, k))
}

// ---------------------------------------------------------------
// Basic lemmas
// ---------------------------------------------------------------

/// The constructive base state satisfies the spec's LInit predicate.
pub proof fn lemma_init_state_satisfies_linit(c: LConstants)
    ensures
        LInit(init_state(), c),
{
}

/// Every labelled action is one LNextAtomic step: the label is a sound
/// witness for the disjunction. This is the bridge to the oracle
/// (raft_refinement.rs) and to the 17-branch atomic spec.
pub proof fn lemma_action_refines_atomic(
    label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>,
)
    requires
        action_holds(label, s, s_, c, sent),
    ensures
        LNextAtomic(s, s_, c),
{
    match label {
        ActionLabel::Timeout => {
            assert(LTimeout(s, s_, c, s_.current_term, sent) && timeout_ok(s, c));
        },
        ActionLabel::StepDown { new_term } => {
            assert(LStepDown(s, s_, c, new_term, sent));
        },
        ActionLabel::GrantVote {
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
        } => {
            assert(LGrantVote(
                s, s_, c,
                candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
                sent,
            ) && candidate_log_ok(s, candidate_last_log_term, candidate_last_log_index));
        },
        ActionLabel::ReceiveVoteGranted { vote_term, vote_granted, voter } => {
            assert(LReceiveVoteGranted(s, s_, c, vote_term, vote_granted, voter, sent));
        },
        ActionLabel::BecomeLeader => {
            assert(LBecomeLeader(s, s_, c, sent));
        },
        ActionLabel::ClientRequest { value } => {
            assert(LClientRequest(s, s_, c, value, sent));
        },
        ActionLabel::HandleAppendResponse {
            resp_term, resp_success, resp_match_index, resp_follower, follower, new_match_index,
        } => {
            assert(LHandleAppendResponse(
                s, s_, c,
                resp_term, resp_success, resp_match_index, resp_follower, follower,
                new_match_index, sent,
            ));
        },
        ActionLabel::AdvanceCommitIndex { new_commit_index } => {
            assert(LAdvanceCommitIndex(s, s_, c, new_commit_index, sent));
        },
        ActionLabel::RejectAppendEntries { ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx } => {
            assert(LRejectAppendEntries(
                s, s_, c, ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx, sent,
            ));
        },
        ActionLabel::RejectVote {
            candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
        } => {
            assert(LRejectVote(
                s, s_, c,
                candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id,
                sent,
            ));
        },
        ActionLabel::StepAside => {
            assert(LStepAside(s, s_, c, sent));
        },
        ActionLabel::SendAppendEntries {
            follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry,
            leader_commit, read_ctx,
        } => {
            assert(LSendAppendEntries(s, s_, c, follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx, sent));
        },
        ActionLabel::FollowerAppendEntries {
            ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change,
            ae_has_entry, ae_leader_commit,
        } => {
            assert(LFollowerAppendEntries(s, s_, c, ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change, ae_has_entry, ae_leader_commit, sent, ));
        },
        ActionLabel::FollowerHeartbeat { ae_term, ae_leader_commit, ae_read_ctx } => {
            assert(LFollowerHeartbeat(s, s_, c, ae_term, ae_leader_commit, ae_read_ctx, sent));
        },
        ActionLabel::FollowerStaleAppend { ae_term, ae_prev_index } => {
            assert(LFollowerStaleAppend(s, s_, c, ae_term, ae_prev_index, sent));
        },
        ActionLabel::ShareCommit { commit, commit_term } => {
            assert(LShareCommit(s, s_, c, commit, commit_term, sent));
        },
        ActionLabel::LearnCommit { info_term, commit, commit_term } => {
            assert(LLearnCommit(s, s_, c, info_term, commit, commit_term, sent));
        },
        ActionLabel::ReadRequest { ctx, read_index, has_origin, origin } => {
            assert(LReadRequest(s, s_, c, ctx, read_index, has_origin, origin, sent));
        },
        ActionLabel::ReadRecvAck { ack_term, ctx, voter, lo } => {
            assert(LReadRecvAck(s, s_, c, ack_term, ctx, voter, lo, sent));
        },
        ActionLabel::ReadAnswer { ctx } => { assert(LReadAnswer(s, s_, c, ctx, sent)); },
        ActionLabel::Flush { new_len } => { assert(LFlush(s, s_, c, new_len, sent)); },
        ActionLabel::Restart { resume, new_commit } => { assert(LRestart(s, s_, c, resume, new_commit, sent)); },
        ActionLabel::TakeReadAnswer => { assert(LTakeReadAnswer(s, s_, c, sent)); },
        ActionLabel::LoadConfig => { assert(LLoadConfig(s, s_, c, sent)); },
        ActionLabel::ProposeConfChange { change } => { assert(LProposeConfChange(s, s_, c, change, sent)); },
        ActionLabel::ApplyConfChange { conf_index } => { assert(LApplyConfChange(s, s_, c, conf_index, sent)); },
        ActionLabel::SendSnapshot { follower, snap_index } => { assert(LSendSnapshot(s, s_, c, follower, snap_index, sent)); },
        ActionLabel::InstallSnapshot { term, index, snap_term, prefix } => {
            assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, sent));
        },
        ActionLabel::HandleAppendReject {
            resp_term, resp_success, resp_match_index, resp_follower, follower, new_next_index,
        } => {
            assert(LHandleAppendReject(
                s, s_, c, resp_term, resp_success, resp_match_index, resp_follower,
                follower, new_next_index, sent,
            ));
        },
    }
}

/// The empty log refines vacuously.
pub proof fn lemma_empty_log_refines(c: LConstants)
    ensures
        refines(Seq::<Entry>::empty(), c),
        log_inv(Seq::<Entry>::empty(), c),
{
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(Seq::<Entry>::empty(), i, j) implies
        segment_refines(Seq::<Entry>::empty(), i, j, c)
    by {
        assert(j <= 0);
    }
    assert(last_boundary(Seq::<Entry>::empty()) == 0);
    assert(Seq::<Entry>::empty().take(0) =~= Seq::<Entry>::empty());
}

// ---------------------------------------------------------------
// Prefix stability under push
// ---------------------------------------------------------------

/// Pushing an entry does not disturb any strict prefix.
pub proof fn lemma_take_push(log: Seq<Entry>, e: Entry, j: int)
    requires
        0 <= j <= log.len(),
    ensures
        log.push(e).take(j) == log.take(j),
{
    assert(log.push(e).take(j) =~= log.take(j));
}

/// `sends_between` over a range that ends before the push is unchanged.
pub proof fn lemma_sends_between_push(log: Seq<Entry>, e: Entry, lo: int, hi: int)
    requires
        hi <= log.len(),
    ensures
        sends_between(log.push(e), lo, hi) == sends_between(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_sends_between_push(log, e, lo, hi - 1);
    }
}

/// No `Close` sits at or after the last boundary: the open segment really
/// is open.
pub proof fn lemma_no_close_after_last_boundary(log: Seq<Entry>)
    ensures
        forall|k: int|
            last_boundary(log) <= k < log.len() ==> !is_close(#[trigger] log[k]),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_no_close_after_last_boundary(log.drop_last());
        lemma_last_boundary_is_boundary(log.drop_last());
        assert forall|k: int|
            last_boundary(log) <= k < log.len() implies !is_close(#[trigger] log[k])
        by {
            if k < log.len() - 1 {
                assert(log.drop_last()[k] == log[k]);
            }
        }
    }
}

/// The G2 workhorse, first half: appending a non-`Close` entry (Set / Recv /
/// Send) leaves the closed prefix, and therefore `log_inv`, untouched.
/// Mid-segment states keep the invariant for free.
pub proof fn lemma_log_inv_push_non_close(log: Seq<Entry>, e: Entry, c: LConstants)
    requires
        log_inv(log, c),
        !is_close(e),
    ensures
        log_inv(log.push(e), c),
        last_boundary(log.push(e)) == last_boundary(log),
{
    let pushed = log.push(e);
    assert(pushed.last() == e);
    assert(pushed.drop_last() =~= log);
    assert(last_boundary(pushed) == last_boundary(log));
    lemma_last_boundary_is_boundary(log);
    lemma_take_push(log, e, last_boundary(log));
}

/// The G2 workhorse, second half: closing a segment. If the closed prefix
/// refined before, and the one new segment is a valid atomic step, the
/// whole extended log's closed prefix refines. The caller (the handler
/// closing the action) owes exactly `action_holds` for the new segment --
/// nothing about older segments is re-proved.
pub proof fn lemma_log_inv_push_close(log: Seq<Entry>, label: ActionLabel, c: LConstants)
    requires
        log_inv(log, c),
        action_holds(
            label,
            replay(log.take(last_boundary(log))),
            replay(log),
            c,
            sends_between(log, last_boundary(log), log.len() as int),
        ),
    ensures
        log_inv(log.push(Entry::Close(label)), c),
        last_boundary(log.push(Entry::Close(label))) == log.len() + 1,
{
    let b = last_boundary(log);
    let e = Entry::Close(label);
    let pushed = log.push(e);
    let n = log.len() as int;

    assert(pushed.last() == e);
    assert(last_boundary(pushed) == n + 1);
    assert(pushed.take(n + 1) =~= pushed);

    lemma_no_close_after_last_boundary(log);
    lemma_last_boundary_is_boundary(log);

    // replay is unchanged by the Close entry, and the closed prefix of the
    // old log is undisturbed.
    assert(pushed.drop_last() =~= log);
    assert(replay(pushed) == replay(log));
    lemma_take_push(log, e, b);

    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_refines(pushed, i, j, c)
    by {
        if j == n + 1 {
            // The new segment: its start can only be the old last boundary.
            // Anything earlier would have a Close in between (at b-1);
            // anything later is not a boundary (no Close in [b, n)).
            if i < b {
                assert(b > 0);
                assert(is_close(log[b - 1]));
                assert(pushed[b - 1] == log[b - 1]);
                assert(i <= b - 1 < j - 1);
                assert(false);
            }
            if i > b {
                assert(is_close(pushed[i - 1]));
                assert(pushed[i - 1] == log[i - 1]);
                assert(b <= i - 1 < n);
                assert(false);
            }
            assert(i == b);
            assert(pushed.take(b) == log.take(b));
            assert(pushed.take(j) =~= pushed);
            assert(replay(pushed.take(j)) == replay(log));
            // sends: the Close at position n contributes nothing.
            lemma_sends_between_push(log, e, b, n);
            assert(sends_between(pushed, b, n + 1) == sends_between(pushed, b, n));
            assert(close_label(pushed[j - 1]) == label);
        } else {
            // An old segment, entirely inside the old closed prefix.
            assert(j - 1 < n);
            assert(pushed[j - 1] == log[j - 1]);
            assert(is_close(log[j - 1]));
            // j <= b because there is no Close at or after b in log.
            assert(j <= b);
            // It was adjacent in log.take(b) as well.
            assert(adjacent_boundaries(log.take(b), i, j)) by {
                if i > 0 {
                    assert(pushed[i - 1] == log[i - 1]);
                    assert(log.take(b)[i - 1] == log[i - 1]);
                }
                assert(log.take(b)[j - 1] == log[j - 1]);
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log.take(b)[k])
                by {
                    assert(log.take(b)[k] == log[k]);
                    assert(pushed[k] == log[k]);
                }
            }
            assert(segment_refines(log.take(b), i, j, c));
            // Transport the segment's pieces from log.take(b) to pushed.
            assert(log.take(b).take(i) =~= pushed.take(i));
            assert(log.take(b).take(j) =~= pushed.take(j));
            lemma_sends_between_take_prefix(log, b, i, j);
            lemma_sends_between_push(log, e, i, j);
            assert(close_label(log.take(b)[j - 1]) == close_label(pushed[j - 1]));
        }
    }
}

/// `last_boundary` is itself a boundary.
pub proof fn lemma_last_boundary_is_boundary(log: Seq<Entry>)
    ensures
        is_boundary(log, last_boundary(log)),
        0 <= last_boundary(log) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_last_boundary_is_boundary(log.drop_last());
        let b = last_boundary(log.drop_last());
        if b > 0 {
            assert(log.drop_last()[b - 1] == log[b - 1]);
        }
    }
}

/// `sends_between` computed inside a prefix agrees with the full log.
pub proof fn lemma_sends_between_take_prefix(log: Seq<Entry>, b: int, lo: int, hi: int)
    requires
        0 <= lo,
        hi <= b <= log.len(),
    ensures
        sends_between(log.take(b), lo, hi) == sends_between(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_sends_between_take_prefix(log, b, lo, hi - 1);
        assert(log.take(b)[hi - 1] == log[hi - 1]);
    }
}

// ---------------------------------------------------------------
// Single-push unfolding helpers (what an instrumented handler uses
// after each appended entry)
// ---------------------------------------------------------------

/// Appending a `Set` advances the replayed state by exactly that write.
pub proof fn lemma_replay_push_set(log: Seq<Entry>, f: LogField, v: LogValue)
    ensures
        replay(log.push(Entry::Set(f, v))) == apply_set(replay(log), f, v),
{
    let pushed = log.push(Entry::Set(f, v));
    assert(pushed.drop_last() =~= log);
}

/// Appending a Recv / Send / Close leaves the replayed state unchanged.
pub proof fn lemma_replay_push_passive(log: Seq<Entry>, e: Entry)
    requires
        !(e is Set),
    ensures
        replay(log.push(e)) == replay(log),
{
    let pushed = log.push(e);
    assert(pushed.drop_last() =~= log);
}

/// Appending a `Send` appends its payload to the open segment's output.
pub proof fn lemma_sends_between_push_send(log: Seq<Entry>, dst: int, m: LRaftMessage, lo: int)
    requires
        0 <= lo <= log.len(),
    ensures
        sends_between(log.push(Entry::Send(dst, m)), lo, log.len() as int + 1)
            == sends_between(log, lo, log.len() as int).push(m),
{
    let pushed = log.push(Entry::Send(dst, m));
    lemma_sends_between_push(log, Entry::Send(dst, m), lo, log.len() as int);
}

/// Appending a non-`Send` leaves the open segment's output unchanged.
pub proof fn lemma_sends_between_push_non_send(log: Seq<Entry>, e: Entry, lo: int)
    requires
        !(e is Send),
        0 <= lo <= log.len(),
    ensures
        sends_between(log.push(e), lo, log.len() as int + 1)
            == sends_between(log, lo, log.len() as int),
{
    lemma_sends_between_push(log, e, lo, log.len() as int);
}

// ---------------------------------------------------------------
// Well-formedness maintenance
// ---------------------------------------------------------------

/// `fully_closed` subsumes the two open-segment disciplines.
pub proof fn lemma_fully_closed_props(log: Seq<Entry>)
    requires
        fully_closed(log),
    ensures
        no_open_writes(log),
        no_open_sends(log),
        replay(log.take(last_boundary(log))) == replay(log),
{
    assert(log.take(log.len() as int) =~= log);
}

/// `group_trigger` looks only at positions before `upto`, so a push
/// beyond `upto` cannot change it.
pub proof fn lemma_group_trigger_push(log: Seq<Entry>, e: Entry, j: int)
    requires
        0 <= j <= log.len(),
    ensures
        group_trigger(log.push(e), j) == group_trigger(log, j),
    decreases j,
{
    if j > 0 {
        assert(log.push(e)[j - 1] == log[j - 1]);
        if !is_opener(log[j - 1]) {
            lemma_group_trigger_push(log, e, j - 1);
        }
    }
}

// ---------------------------------------------------------------
// The instrumentation API: one bundled lemma per kind of push.
// A handler calls exactly one of these after each appended entry.
// ---------------------------------------------------------------

/// Push a Set / Send: keeps log_inv, wf, the closed prefix, and the
/// current group's trigger.
pub proof fn lemma_push_plain(log: Seq<Entry>, e: Entry, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
        !is_opener(e),
        !is_close(e),
    ensures
        log_inv(log.push(e), c),
        wf(log.push(e)),
        last_boundary(log.push(e)) == last_boundary(log),
        log.push(e).take(last_boundary(log)) == log.take(last_boundary(log)),
        group_trigger(log.push(e), log.push(e).len() as int)
            == group_trigger(log, log.len() as int),
{
    let pushed = log.push(e);
    lemma_log_inv_push_non_close(log, e, c);
    lemma_last_boundary_is_boundary(log);
    lemma_take_push(log, e, last_boundary(log));
    lemma_group_trigger_push(log, e, log.len() as int);
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int|
        0 <= k < pushed.len() && is_opener(#[trigger] pushed[k]) implies is_boundary(pushed, k)
    by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            if k > 0 {
                assert(pushed[k - 1] == log[k - 1]);
            }
        }
    }
    assert forall|k: int|
        0 <= k < pushed.len() && is_close(#[trigger] pushed[k]) implies
        label_compatible(close_label(pushed[k]), group_trigger(pushed, k))
    by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_group_trigger_push(log, e, k);
        }
    }
}

/// Push a group opener (Recv / Tick). Only legal on a fully closed log:
/// a trigger cannot fire in the middle of an action (rule W1).
pub proof fn lemma_push_opener(log: Seq<Entry>, e: Entry, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
        fully_closed(log),
        is_opener(e),
    ensures
        log_inv(log.push(e), c),
        wf(log.push(e)),
        last_boundary(log.push(e)) == last_boundary(log),
        log.push(e).take(last_boundary(log)) == log.take(last_boundary(log)),
        group_trigger(log.push(e), log.push(e).len() as int) == Option::Some(e),
{
    let pushed = log.push(e);
    assert(!is_close(e));
    lemma_log_inv_push_non_close(log, e, c);
    lemma_last_boundary_is_boundary(log);
    lemma_take_push(log, e, last_boundary(log));
    // The push position is a boundary: the log is fully closed, so its
    // last entry (if any) is a Close.
    if log.len() > 0 {
        if !is_close(log.last()) {
            lemma_last_boundary_is_boundary(log.drop_last());
            assert(last_boundary(log) == last_boundary(log.drop_last()));
            assert(false);
        }
    }
    assert(is_boundary(pushed, log.len() as int));
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int|
        0 <= k < pushed.len() && is_opener(#[trigger] pushed[k]) implies is_boundary(pushed, k)
    by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            if k > 0 {
                assert(pushed[k - 1] == log[k - 1]);
            }
        }
    }
    assert forall|k: int|
        0 <= k < pushed.len() && is_close(#[trigger] pushed[k]) implies
        label_compatible(close_label(pushed[k]), group_trigger(pushed, k))
    by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        lemma_group_trigger_push(log, e, k);
    }
}

/// Close the open segment. The caller owes exactly: the segment is one
/// atomic action (action_holds) and the label is justified by the group's
/// trigger (label_compatible). Restores fully_closed.
pub proof fn lemma_push_close(log: Seq<Entry>, label: ActionLabel, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
        action_holds(
            label,
            replay(log.take(last_boundary(log))),
            replay(log),
            c,
            sends_between(log, last_boundary(log), log.len() as int),
        ),
        label_compatible(label, group_trigger(log, log.len() as int)),
    ensures
        log_inv(log.push(Entry::Close(label)), c),
        wf(log.push(Entry::Close(label))),
        fully_closed(log.push(Entry::Close(label))),
        replay(log.push(Entry::Close(label))) == replay(log),
        group_trigger(log.push(Entry::Close(label)), log.push(Entry::Close(label)).len() as int)
            == group_trigger(log, log.len() as int),
{
    let e = Entry::Close(label);
    let pushed = log.push(e);
    lemma_log_inv_push_close(log, label, c);
    lemma_replay_push_passive(log, e);
    lemma_group_trigger_push(log, e, log.len() as int);
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int|
        0 <= k < pushed.len() && is_opener(#[trigger] pushed[k]) implies is_boundary(pushed, k)
    by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        if k > 0 {
            assert(pushed[k - 1] == log[k - 1]);
        }
    }
    assert forall|k: int|
        0 <= k < pushed.len() && is_close(#[trigger] pushed[k]) implies
        label_compatible(close_label(pushed[k]), group_trigger(pushed, k))
    by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_group_trigger_push(log, e, k);
        } else {
            assert(pushed[k] == e);
            lemma_group_trigger_push(log, e, log.len() as int);
        }
    }
}

// ---------------------------------------------------------------
// The segment-view API: derived quantities of the open segment, and
// one bundled lemma per push kind stated purely in those terms. This
// is the surface a handler (or the future instrumentation macro)
// touches; the evolution of every derived quantity is the library's
// problem, not the caller's.
// ---------------------------------------------------------------

/// The frozen state at the open segment's start.
pub open spec fn seg_state(log: Seq<Entry>) -> LState {
    replay(log.take(last_boundary(log)))
}

/// What the open segment has sent so far.
pub open spec fn seg_sends(log: Seq<Entry>) -> Seq<LRaftMessage> {
    sends_between(log, last_boundary(log), log.len() as int)
}

/// The current group's trigger.
pub open spec fn seg_trigger(log: Seq<Entry>) -> Option<Entry> {
    group_trigger(log, log.len() as int)
}

/// Open a group: fresh segment whose start state is the current replay.
pub proof fn lemma_seg_open(log: Seq<Entry>, e: Entry, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
        fully_closed(log),
        is_opener(e),
    ensures
        log_inv(log.push(e), c),
        wf(log.push(e)),
        replay(log.push(e)) == replay(log),
        seg_state(log.push(e)) == replay(log),
        seg_sends(log.push(e)) == Seq::<LRaftMessage>::empty(),
        seg_trigger(log.push(e)) == Option::Some(e),
        log.push(e).len() == log.len() + 1,
{
    let pushed = log.push(e);
    lemma_push_opener(log, e, c);
    lemma_replay_push_passive(log, e);
    lemma_fully_closed_props(log);
    lemma_sends_between_push_non_send(log, e, last_boundary(log));
    assert(log.take(last_boundary(log)) =~= log);
}

/// Append a state write: replay advances by exactly that write; the
/// segment's start state, sends and trigger are untouched.
pub proof fn lemma_seg_set(log: Seq<Entry>, f: LogField, v: LogValue, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
    ensures
        log_inv(log.push(Entry::Set(f, v)), c),
        wf(log.push(Entry::Set(f, v))),
        replay(log.push(Entry::Set(f, v))) == apply_set(replay(log), f, v),
        seg_state(log.push(Entry::Set(f, v))) == seg_state(log),
        seg_sends(log.push(Entry::Set(f, v))) == seg_sends(log),
        seg_trigger(log.push(Entry::Set(f, v))) == seg_trigger(log),
{
    let e = Entry::Set(f, v);
    lemma_push_plain(log, e, c);
    lemma_replay_push_set(log, f, v);
    lemma_last_boundary_is_boundary(log);
    lemma_sends_between_push_non_send(log, e, last_boundary(log));
}

/// Append a send: it lands at the end of the segment's output; the
/// replayed state and the segment's start state are untouched.
pub proof fn lemma_seg_send(log: Seq<Entry>, dst: int, m: LRaftMessage, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
    ensures
        log_inv(log.push(Entry::Send(dst, m)), c),
        wf(log.push(Entry::Send(dst, m))),
        replay(log.push(Entry::Send(dst, m))) == replay(log),
        seg_state(log.push(Entry::Send(dst, m))) == seg_state(log),
        seg_sends(log.push(Entry::Send(dst, m))) == seg_sends(log).push(m),
        seg_trigger(log.push(Entry::Send(dst, m))) == seg_trigger(log),
{
    let e = Entry::Send(dst, m);
    lemma_push_plain(log, e, c);
    lemma_replay_push_passive(log, e);
    lemma_last_boundary_is_boundary(log);
    lemma_sends_between_push_send(log, dst, m, last_boundary(log));
}

/// Close the segment. The caller owes exactly the two tickets, both
/// stated in segment-view terms: the segment is the claimed atomic
/// action, and the label matches the group's trigger.
pub proof fn lemma_seg_close(log: Seq<Entry>, label: ActionLabel, c: LConstants)
    requires
        log_inv(log, c),
        wf(log),
        action_holds(label, seg_state(log), replay(log), c, seg_sends(log)),
        label_compatible(label, seg_trigger(log)),
    ensures
        log_inv(log.push(Entry::Close(label)), c),
        wf(log.push(Entry::Close(label))),
        fully_closed(log.push(Entry::Close(label))),
        replay(log.push(Entry::Close(label))) == replay(log),
        seg_trigger(log.push(Entry::Close(label))) == seg_trigger(log),
{
    lemma_push_close(log, label, c);
}

// ---------------------------------------------------------------
// The log-layer entry theorem (design doc §3.3, machine form):
// a closed, refining log IS a behavior of the atomic spec.
// ---------------------------------------------------------------

/// A behavior of the atomic spec: starts in an LInit state and steps
/// through LNextAtomic.
pub open spec fn is_behavior(tr: Seq<LState>, c: LConstants) -> bool {
    &&& tr.len() > 0
    &&& LInit(tr[0], c)
    &&& forall|i: int| 0 <= i < tr.len() - 1 ==> LNextAtomic(#[trigger] tr[i], tr[i + 1], c)
}

/// The segment boundaries of a log, in order: position 0, plus the
/// position just after every Close.
pub open spec fn boundaries(log: Seq<Entry>) -> Seq<int>
    decreases log.len(),
{
    if log.len() == 0 {
        seq![0int]
    } else if is_close(log.last()) {
        boundaries(log.drop_last()).push(log.len() as int)
    } else {
        boundaries(log.drop_last())
    }
}

/// The state trajectory a log induces: the replayed state at every
/// segment boundary.
pub open spec fn trace_of(log: Seq<Entry>) -> Seq<LState> {
    Seq::new(boundaries(log).len(), |i: int| replay(log.take(boundaries(log)[i])))
}

/// Structural facts about the boundary sequence.
pub proof fn lemma_boundaries_basic(log: Seq<Entry>)
    ensures
        boundaries(log).len() >= 1,
        boundaries(log)[0] == 0,
        boundaries(log).last() == last_boundary(log),
        forall|k: int|
            0 <= k < boundaries(log).len() ==> 0 <= #[trigger] boundaries(log)[k] <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_boundaries_basic(log.drop_last());
    }
}

/// Appending non-Close entries does not add boundaries.
pub proof fn lemma_boundaries_no_close_ext(l1: Seq<Entry>, l2: Seq<Entry>)
    requires
        l1.len() <= l2.len(),
        l2.take(l1.len() as int) == l1,
        forall|k: int| l1.len() <= k < l2.len() ==> !is_close(#[trigger] l2[k]),
    ensures
        boundaries(l2) == boundaries(l1),
    decreases l2.len() - l1.len(),
{
    if l1.len() == l2.len() {
        assert(l2.take(l1.len() as int) =~= l2);
    } else {
        let dl = l2.drop_last();
        assert(!is_close(l2.last()));
        assert(dl.take(l1.len() as int) =~= l2.take(l1.len() as int));
        assert forall|k: int| l1.len() <= k < dl.len() implies !is_close(#[trigger] dl[k]) by {
            assert(dl[k] == l2[k]);
        }
        lemma_boundaries_no_close_ext(l1, dl);
    }
}

/// Refinement restricts to any prefix: segments are local objects.
pub proof fn lemma_refines_restrict(log: Seq<Entry>, b: int, c: LConstants)
    requires
        refines(log, c),
        0 <= b <= log.len(),
    ensures
        refines(log.take(b), c),
{
    let lp = log.take(b);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(lp, i, j) implies segment_refines(lp, i, j, c)
    by {
        // Adjacency transfers from the prefix to the full log.
        assert(adjacent_boundaries(log, i, j)) by {
            if i > 0 {
                assert(lp[i - 1] == log[i - 1]);
            }
            assert(lp[j - 1] == log[j - 1]);
            assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by {
                assert(lp[k] == log[k]);
            }
        }
        assert(segment_refines(log, i, j, c));
        // Transport the segment's pieces back into the prefix.
        assert(lp.take(i) =~= log.take(i));
        assert(lp.take(j) =~= log.take(j));
        lemma_sends_between_take_prefix(log, b, i, j);
        assert(close_label(lp[j - 1]) == close_label(log[j - 1]));
    }
}

/// THE ENTRY THEOREM -- the reusable half of the method, stated once,
/// about logs only, blind to any implementation:
///
///     every fully closed log whose segments each refine an atomic
///     action induces (via replay at its boundaries) a genuine behavior
///     of the atomic spec: LInit at the start, LNextAtomic at every step.
///
/// The implementation-side induction (coupling + inv maintenance)
/// delivers the premises for every reachable log; this theorem converts
/// them into the spec-level conclusion.
pub proof fn theorem_log_refines(log: Seq<Entry>, c: LConstants)
    requires
        log_inv(log, c),
        fully_closed(log),
    ensures
        is_behavior(trace_of(log), c),
    decreases log.len(),
{
    lemma_boundaries_basic(log);
    if log.len() == 0 {
        assert(boundaries(log) =~= seq![0int]);
        assert(log.take(0) =~= log);
        lemma_init_state_satisfies_linit(c);
        assert(trace_of(log)[0] == init_state());
    } else {
        // A fully closed non-empty log ends in a Close.
        if !is_close(log.last()) {
            lemma_last_boundary_is_boundary(log.drop_last());
            assert(last_boundary(log) == last_boundary(log.drop_last()));
            assert(false);
        }
        let dl = log.drop_last();
        let pb = last_boundary(dl);
        lemma_last_boundary_is_boundary(dl);
        let lp = log.take(pb);
        let n = log.len() as int;

        // The closed prefix before the final segment is itself fully
        // closed and refining.
        if pb > 0 {
            assert(dl[pb - 1] == log[pb - 1]);
            assert(lp[pb - 1] == log[pb - 1]);
            assert(lp.last() == lp[pb - 1]);
            assert(is_close(lp.last()));
        } else {
            assert(lp =~= Seq::<Entry>::empty());
        }
        assert(fully_closed(lp));
        assert(log.take(last_boundary(log)) =~= log);
        assert(refines(log, c));
        lemma_refines_restrict(log, pb, c);
        assert(lp.take(last_boundary(lp)) =~= lp);
        assert(log_inv(lp, c));

        // Induction on the strictly shorter closed prefix.
        theorem_log_refines(lp, c);

        // boundaries(log) == boundaries(lp) + [n].
        lemma_no_close_after_last_boundary(dl);
        assert(dl.take(pb) =~= lp);
        assert forall|k: int| lp.len() <= k < dl.len() implies !is_close(#[trigger] dl[k]) by {}
        lemma_boundaries_no_close_ext(lp, dl);
        assert(boundaries(log) == boundaries(lp).push(n));

        // The traces agree on the prefix, and the new last state is
        // replay(log).
        lemma_boundaries_basic(lp);
        let tp = trace_of(lp);
        let t = trace_of(log);
        assert(t.len() == tp.len() + 1);
        assert forall|x: int| 0 <= x < tp.len() implies t[x] == tp[x] by {
            let bx = boundaries(lp)[x];
            assert(boundaries(log)[x] == bx);
            assert(0 <= bx <= lp.len());
            assert(log.take(bx) =~= lp.take(bx));
        }
        assert(boundaries(lp).last() == pb);
        assert(lp.take(pb) =~= lp);
        assert(tp[tp.len() - 1] == replay(lp));
        assert(boundaries(log)[t.len() - 1] == n);
        assert(log.take(n) =~= log);
        assert(t[t.len() - 1] == replay(log));

        // The final segment is one atomic step.
        assert(adjacent_boundaries(log, pb, n)) by {
            if pb > 0 {
                assert(is_close(log[pb - 1]));
            }
            assert forall|k: int| pb <= k < n - 1 implies !is_close(#[trigger] log[k]) by {
                assert(dl[k] == log[k]);
            }
        }
        assert(segment_refines(log, pb, n, c));
        assert(replay(log.take(pb)) == replay(lp));
        assert(replay(log.take(n)) == replay(log));
        lemma_action_refines_atomic(
            close_label(log[n - 1]), replay(lp), replay(log), c,
            sends_between(log, pb, n),
        );
        assert(LNextAtomic(replay(lp), replay(log), c));

        // Assemble the behavior.
        assert(t[0] == tp[0]);
        assert(LInit(t[0], c));
        assert forall|i: int| 0 <= i < t.len() - 1 implies
            LNextAtomic(#[trigger] t[i], t[i + 1], c)
        by {
            if i < tp.len() - 1 {
                assert(t[i] == tp[i]);
                assert(t[i + 1] == tp[i + 1]);
                assert(LNextAtomic(tp[i], tp[i + 1], c));
            } else {
                assert(i == tp.len() - 1);
                assert(t[i] == tp[tp.len() - 1]);
                assert(t[i + 1] == replay(log));
            }
        }
    }
}

// ---------------------------------------------------------------
// Non-vacuity witness: a concrete StepDown ; GrantVote run
// ---------------------------------------------------------------

/// End-to-end witness that the machinery is not vacuous, and the minimal
/// G2 example: one incoming RequestVote closes TWO atomic actions. The
/// log is built entry by entry the way an instrumented handler would,
/// and `log_inv` holds at every intermediate (mid-segment) state.
pub proof fn lemma_witness_stepdown_then_grantvote(c: LConstants)
    ensures
        exists|log: Seq<Entry>| #![auto]
            log_inv(log, c) && last_boundary(log) == log.len()
            && replay(log).current_term == 5int
            && replay(log).voted_for == 9int,
{
    let m = LRaftMessage::RequestVote {
        term: 5int, candidate: 9int, last_log_index: 0int, last_log_term: 0int,
    };
    let resp = LRaftMessage::VoteResponse {
        term: 5int, granted: true, voter: c.my_id,
    };

    let l0 = Seq::<Entry>::empty();
    lemma_empty_log_refines(c);
    assert(replay(l0) == init_state());

    // -- receive the message; step_down writes term and clears vote state --
    let e1 = Entry::Recv(0int, m);
    let l1 = l0.push(e1);
    lemma_log_inv_push_non_close(l0, e1, c);
    lemma_replay_push_passive(l0, e1);

    let e2 = Entry::Set(LogField::CurrentTerm, LogValue::VInt(5int));
    let l2 = l1.push(e2);
    lemma_log_inv_push_non_close(l1, e2, c);
    lemma_replay_push_set(l1, LogField::CurrentTerm, LogValue::VInt(5int));

    let e3 = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower));
    let l3 = l2.push(e3);
    lemma_log_inv_push_non_close(l2, e3, c);
    lemma_replay_push_set(l2, LogField::Role, LogValue::VRole(LServerRole::Follower));

    let e4 = Entry::Set(LogField::HasVoted, LogValue::VBool(false));
    let l4 = l3.push(e4);
    lemma_log_inv_push_non_close(l3, e4, c);
    lemma_replay_push_set(l3, LogField::HasVoted, LogValue::VBool(false));

    let e5 = Entry::Set(LogField::VotedFor, LogValue::VInt(0int));
    let l5 = l4.push(e5);
    lemma_log_inv_push_non_close(l4, e5, c);
    lemma_replay_push_set(l4, LogField::VotedFor, LogValue::VInt(0int));

    let e6 = Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
    let l6 = l5.push(e6);
    lemma_log_inv_push_non_close(l5, e6, c);
    lemma_replay_push_set(l5, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));

    // -- close the StepDown segment --
    let s_mid = replay(l6);
    assert(s_mid.current_term == 5int);
    assert(last_boundary(l6) == 0);
    assert(l6.take(0) =~= Seq::<Entry>::empty());
    assert(replay(l6.take(0)) == init_state());
    assert(sends_between(l6, 0, 6) == Seq::<LRaftMessage>::empty()) by {
        lemma_sends_between_push_non_send(l5, e6, 0);
        lemma_sends_between_push_non_send(l4, e5, 0);
        lemma_sends_between_push_non_send(l3, e4, 0);
        lemma_sends_between_push_non_send(l2, e3, 0);
        lemma_sends_between_push_non_send(l1, e2, 0);
        lemma_sends_between_push_non_send(l0, e1, 0);
    }
    let step_down = ActionLabel::StepDown { new_term: 5int };
    assert(LStepDown(init_state(), s_mid, c, 5int, Seq::<LRaftMessage>::empty()));
    lemma_log_inv_push_close(l6, step_down, c);
    let l7 = l6.push(Entry::Close(step_down));
    lemma_replay_push_passive(l6, Entry::Close(step_down));

    // -- grant the vote --
    let e8 = Entry::Set(LogField::HasVoted, LogValue::VBool(true));
    let l8 = l7.push(e8);
    lemma_log_inv_push_non_close(l7, e8, c);
    lemma_replay_push_set(l7, LogField::HasVoted, LogValue::VBool(true));

    let e9 = Entry::Set(LogField::VotedFor, LogValue::VInt(9int));
    let l9 = l8.push(e9);
    lemma_log_inv_push_non_close(l8, e9, c);
    lemma_replay_push_set(l8, LogField::VotedFor, LogValue::VInt(9int));

    let e10 = Entry::Send(0int, resp);
    let l10 = l9.push(e10);
    lemma_log_inv_push_non_close(l9, e10, c);
    lemma_replay_push_passive(l9, e10);

    // -- close the GrantVote segment --
    let s_final = replay(l10);
    assert(last_boundary(l10) == 7);
    assert(l10.take(7) =~= l7);
    assert(replay(l10.take(7)) == s_mid);
    assert(sends_between(l10, 7, 10) == seq![resp]) by {
        lemma_sends_between_push_send(l9, 0int, resp, 7);
        lemma_sends_between_push_non_send(l8, e9, 7);
        lemma_sends_between_push_non_send(l7, e8, 7);
        assert(sends_between(l7, 7, 7) == Seq::<LRaftMessage>::empty());
        assert(Seq::<LRaftMessage>::empty().push(resp) =~= seq![resp]);
    }
    let grant = ActionLabel::GrantVote {
        candidate_term: 5int,
        candidate_last_log_term: 0int,
        candidate_last_log_index: 0int,
        candidate_id: 9int,
    };
    assert(LGrantVote(s_mid, s_final, c, 5int, 0int, 0int, 9int, seq![resp]));
    lemma_log_inv_push_close(l10, grant, c);
    let l11 = l10.push(Entry::Close(grant));
    lemma_replay_push_passive(l10, Entry::Close(grant));

    assert(log_inv(l11, c) && last_boundary(l11) == l11.len()
        && replay(l11).current_term == 5int && replay(l11).voted_for == 9int);
}


// ---------------------------------------------------------------
// Contract ③ (A4): routing. Where a segment's sends may go, so that the
// per-node log determines the distributed model's packets. A response
// goes back to the group's sender; a leader-driven push goes to its
// follower; the broadcast actions (Timeout) and the spontaneous ones
// place no constraint.
// ---------------------------------------------------------------

/// The destinations the action `label`, triggered by `trigger`, admits.
pub open spec fn dst_ok(label: ActionLabel, trigger: Option<Entry>, dst: int) -> bool {
    match label {
        ActionLabel::SendAppendEntries { follower, .. } => dst == follower,
        ActionLabel::Timeout => true,
        ActionLabel::ShareCommit { .. } => true, // a broadcast, like Timeout
        ActionLabel::ClientRequest { .. } => true,
        ActionLabel::AdvanceCommitIndex { .. } => true,
        ActionLabel::BecomeLeader => true,
        ActionLabel::StepAside => true,
        // [A8] a probe goes to its follower; a read's answers go to the
        // followers that forwarded the reads (not to the echoing peer): the
        // composition routes a ReadIndexResp by the origin the message names
        // (ghost_log_compose `pkt_dst`), so the certificate pins nothing here
        ActionLabel::ReadRequest { .. } => true,
        ActionLabel::ReadRecvAck { .. } => true,
        ActionLabel::ReadAnswer { .. } => true,
        ActionLabel::Flush { .. } => true, // [S8] no sends
        ActionLabel::Restart { .. } => true, // [S8-2] no sends
        // [A9] no sends
        ActionLabel::LoadConfig => true,
        ActionLabel::ProposeConfChange { .. } => true,
        ActionLabel::ApplyConfChange { .. } => true,
        // [A10] a snapshot goes to its follower; the install's reply to the sender (default)
        ActionLabel::SendSnapshot { follower, .. } => dst == follower,
        _ => match trigger {
            Option::Some(Entry::Recv(src, _)) => dst == src,
            _ => false,
        },
    }
}

/// The sends of one closed segment `(i, j)` are routed by its label.
pub open spec fn segment_routed(log: Seq<Entry>, i: int, j: int) -> bool {
    forall|t: int| i <= t < j - 1 && (#[trigger] log[t]) is Send ==>
        dst_ok(close_label(log[j - 1]), group_trigger(log, j - 1), log[t]->Send_0)
}

/// Every closed segment is routed.
pub open spec fn routed(log: Seq<Entry>) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries(log, i, j) ==> segment_routed(log, i, j)
}

/// What a close owes for routing: the open segment's sends go where the
/// label says.
pub open spec fn seg_dsts_ok(log: Seq<Entry>, label: ActionLabel) -> bool {
    forall|t: int| last_boundary(log) <= t < log.len() && (#[trigger] log[t]) is Send ==>
        dst_ok(label, group_trigger(log, log.len() as int), log[t]->Send_0)
}

/// A range with no sends has no `Send` entries.
pub proof fn lemma_no_send_entries(log: Seq<Entry>, lo: int, hi: int)
    requires sends_between(log, lo, hi).len() == 0,
    ensures forall|t: int| lo <= t < hi ==> !((#[trigger] log[t]) is Send),
    decreases hi - lo,
{
    if lo < hi {
        lemma_no_send_entries(log, lo, hi - 1);
    }
}

/// A non-Close push leaves the frontier of the closed prefix where it was.
pub proof fn lemma_last_boundary_push_non_close(log: Seq<Entry>, e: Entry)
    requires !is_close(e),
    ensures last_boundary(log.push(e)) == last_boundary(log),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_routed_empty()
    ensures routed(Seq::<Entry>::empty()),
{
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(Seq::<Entry>::empty(), i, j) implies segment_routed(Seq::<Entry>::empty(), i, j)
    by {
        assert(j <= 0);
    }
}

/// A non-Close push touches no closed segment.
pub proof fn lemma_routed_push_non_close(log: Seq<Entry>, e: Entry)
    requires
        routed(log),
        !is_close(e),
    ensures
        routed(log.push(e)),
{
    let pushed = log.push(e);
    let n = log.len() as int;
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_routed(pushed, i, j)
    by {
        assert(j <= n) by {
            if j == n + 1 { assert(pushed[n] == e); }
        }
        assert(adjacent_boundaries(log, i, j)) by {
            if i > 0 { assert(pushed[i - 1] == log[i - 1]); }
            assert(pushed[j - 1] == log[j - 1]);
            assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by {
                assert(pushed[k] == log[k]);
            }
        }
        lemma_group_trigger_push(log, e, j - 1);
        assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
            dst_ok(close_label(pushed[j - 1]), group_trigger(pushed, j - 1), pushed[t]->Send_0)
        by {
            assert(pushed[t] == log[t]);
            assert(pushed[j - 1] == log[j - 1]);
        }
    }
}

/// A Close routes its own segment; older segments are untouched.
pub proof fn lemma_routed_push_close(log: Seq<Entry>, label: ActionLabel)
    requires
        routed(log),
        seg_dsts_ok(log, label),
    ensures
        routed(log.push(Entry::Close(label))),
{
    let b = last_boundary(log);
    let e = Entry::Close(label);
    let pushed = log.push(e);
    let n = log.len() as int;
    lemma_no_close_after_last_boundary(log);
    lemma_last_boundary_is_boundary(log);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_routed(pushed, i, j)
    by {
        if j == n + 1 {
            if i < b {
                assert(b > 0);
                assert(is_close(log[b - 1]));
                assert(pushed[b - 1] == log[b - 1]);
                assert(i <= b - 1 < j - 1);
                assert(false);
            }
            if i > b {
                assert(is_close(pushed[i - 1]));
                assert(pushed[i - 1] == log[i - 1]);
                assert(b <= i - 1 < n);
                assert(false);
            }
            assert(i == b);
            lemma_group_trigger_push(log, e, n);
            assert(close_label(pushed[n]) == label);
            assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
                dst_ok(close_label(pushed[j - 1]), group_trigger(pushed, j - 1), pushed[t]->Send_0)
            by {
                assert(pushed[t] == log[t]);
            }
        } else {
            assert(j - 1 < n);
            assert(pushed[j - 1] == log[j - 1]);
            assert(adjacent_boundaries(log, i, j)) by {
                if i > 0 { assert(pushed[i - 1] == log[i - 1]); }
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by {
                    assert(pushed[k] == log[k]);
                }
            }
            lemma_group_trigger_push(log, e, j - 1);
            assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
                dst_ok(close_label(pushed[j - 1]), group_trigger(pushed, j - 1), pushed[t]->Send_0)
            by {
                assert(pushed[t] == log[t]);
            }
        }
    }
}

// ---------------------------------------------------------------
// [A11] Growth of a log: what the persistence frontier relies on
// ---------------------------------------------------------------

/// The log only grows: `post` extends `pre`.
pub open spec fn log_grows(pre: Seq<Entry>, post: Seq<Entry>) -> bool {
    &&& post.len() >= pre.len()
    &&& post.take(pre.len() as int) == pre
}

pub proof fn lemma_log_grows_trans(a: Seq<Entry>, b: Seq<Entry>, c: Seq<Entry>)
    requires log_grows(a, b), log_grows(b, c),
    ensures log_grows(a, c),
{
    assert(c.take(a.len() as int) =~= a) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c.take(a.len() as int)[i] == a[i] by {
            assert(c.take(b.len() as int)[i] == b[i]);
            assert(b.take(a.len() as int)[i] == a[i]);
        }
    }
}

pub proof fn lemma_log_grows_push(a: Seq<Entry>, e: Entry)
    ensures log_grows(a, a.push(e)),
{
    assert(a.push(e).take(a.len() as int) =~= a);
}

pub proof fn lemma_log_grows_keeps(a: Seq<Entry>, b: Seq<Entry>, k: int)
    requires log_grows(a, b), 0 <= k < a.len(),
    ensures b[k] == a[k],
{
    assert(b.take(a.len() as int)[k] == a[k]);
}

pub proof fn lemma_log_grows_refl(a: Seq<Entry>)
    ensures log_grows(a, a),
{
    assert(a.take(a.len() as int) =~= a);
}

/// [A11] A push keeps every prefix (the automatic form: what lets `inv`'s
/// `frontier_ok` survive the ghost helpers without a word in each).
pub broadcast proof fn lemma_log_grows_push_auto(a: Seq<Entry>, l: Seq<Entry>, e: Entry)
    requires log_grows(a, l),
    ensures #[trigger] log_grows(a, l.push(e)),
{
    lemma_log_grows_push(l, e);
    lemma_log_grows_trans(a, l, l.push(e));
}


// ---------------------------------------------------------------
// [A11] Open groups and closed prefixes (moved from the port's coupling)
// ---------------------------------------------------------------

/// A log ending in a dangling opener on top of `l0`: the shape a handler
/// leaves when it opened a group for a message and then did nothing.
pub open spec fn dangling_opener(log: Seq<Entry>, l0: Seq<Entry>) -> bool {
    &&& log.len() == l0.len() + 1
    &&& log == l0.push(log.last())
    &&& is_opener(log.last())
}

/// [A11] A `Close` at `k` puts the last boundary past it.
pub proof fn lemma_last_boundary_ge_close(l: Seq<Entry>, k: int)
    requires 0 <= k < l.len(), is_close(l[k]),
    ensures last_boundary(l) >= k + 1,
    decreases l.len(),
{
    if k < l.len() - 1 && !is_close(l.last()) {
        lemma_last_boundary_ge_close(l.drop_last(), k);
        assert(l.drop_last()[k] == l[k]);
    }
}

/// [A11] A fully closed prefix ends at or below the last boundary: what an open
/// group's rollback (`settle`) and the accept rewrite leave untouched.
pub proof fn lemma_closed_prefix_le_last_boundary(f: Seq<Entry>, l: Seq<Entry>)
    requires fully_closed(f), log_grows(f, l),
    ensures f.len() <= last_boundary(l),
{
    lemma_last_boundary_is_boundary(l);
    if f.len() > 0 {
        // a fully closed, non-empty log ends in a Close
        lemma_last_boundary_is_boundary(f.drop_last());
        assert(is_close(f.last()));
        lemma_log_grows_keeps(f, l, f.len() - 1);
        lemma_last_boundary_ge_close(l, f.len() - 1);
    }
}

/// [A11] Rolling a dangling opener back keeps a fully closed prefix.
pub proof fn lemma_log_grows_drop_opener(f: Seq<Entry>, l0: Seq<Entry>, l: Seq<Entry>)
    requires fully_closed(f), log_grows(f, l), dangling_opener(l, l0),
    ensures log_grows(f, l0),
{
    let op = l.last();
    assert(l == l0.push(op));
    lemma_last_boundary_push_non_close(l0, op);
    lemma_closed_prefix_le_last_boundary(f, l);
    lemma_last_boundary_is_boundary(l0);
    lemma_take_push(l0, op, f.len() as int);
    assert(l0.take(f.len() as int) == l.take(f.len() as int));
}

} // verus!
