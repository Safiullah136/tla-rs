//! [O12] What a ticket cannot be: the negative cases of the permission construction, as theorems
//! (`docs/ghost-log/openraft/roadmap.md` §0.5).
//!
//! A ticket is opened only with `segment_ok`: its writes and its exact list of sends are one
//! action of the specification from the state the certified log and the earlier open tickets
//! reach. So a ticket is a recorded transition, and the next ticket starts from its post-state.
//! The lemmas below state what that excludes, one per way a set of individually legal messages
//! could fail to be one legal execution:
//!
//! 1. two permissions for incompatible results (`lemma_no_second_grant`);
//! 2. a permission that admits two outputs of one choice (`lemma_vote_reply_is_one`);
//! 3. a reply justified from a state that is not the action's place in the history
//!    (`lemma_no_stale_refusal`);
//! 6. a state-only step outside the specification (`lemma_no_commit_beyond_log`).
//!
//! (4, the open tickets in the composition, and 5, the check at the send, are statements about
//! the certificates and the Engine's output queue, not about one ticket.)

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, action_holds};
use crate::ports::openraft::coupling::segment::segment_ok;

verus! {

/// 1. After a grant to `a` at term `t`, no group is a grant to another candidate at that term:
/// the first ticket advanced the state the second is checked from, whether or not it is closed.
pub proof fn lemma_no_second_grant(s: LState, c: LConstants, a: int, b: int, llt: int, lli: int, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>)
    requires s.has_voted, s.voted_for == a, a != b,
    ensures !segment_ok(s, c, opener, sets, sends, ActionLabel::GrantVote { candidate_term: s.current_term, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: b }),
{
}

/// 2. A vote's answer is one message: a group that answers a vote request sends exactly one
/// reply, granted under `GrantVote` and refused under `RejectVote`. No ticket holds both.
pub proof fn lemma_vote_reply_is_one(s: LState, s2: LState, c: LConstants, label: ActionLabel, sent: Seq<LRaftMessage>)
    requires action_holds(label, s, s2, c, sent), label is GrantVote || label is RejectVote,
    ensures
        sent.len() == 1,
        sent[0] is VoteResponse,
        sent[0]->VoteResponse_granted == (label is GrantVote),
{
}

/// 3. A refusal carries the term of the state it is recorded from: one computed at an earlier
/// term is not a legal group once a ticket before it has changed the term.
pub proof fn lemma_no_stale_refusal(s: LState, c: LConstants, t0: int, src: int, voter: int, ct: int, llt: int, lli: int, cand: int, opener: Entry, sets: Seq<(LogField, LogValue)>)
    requires s.current_term != t0,
    ensures !segment_ok(s, c, opener, sets, seq![(src, LRaftMessage::VoteResponse { term: t0, granted: false, voter })],
        ActionLabel::RejectVote { candidate_term: ct, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: cand }),
{
    let sends = seq![(src, LRaftMessage::VoteResponse { term: t0, granted: false, voter })];
    crate::ports::openraft::coupling::tickets::lemma_send_msgs_member(sends, 0);
}

/// 6. The leader's commit step has no message to check, and it is checked all the same: a group
/// labelled `AdvanceCommitIndex` that would move the commit index beyond the log is not a legal
/// group, so it cannot be recorded; and a change that is not recorded breaks the coupling of the
/// code's state to the replay of the log, which every handler ends with.
pub proof fn lemma_no_commit_beyond_log(s: LState, s2: LState, c: LConstants, n: int, sent: Seq<LRaftMessage>)
    requires action_holds(ActionLabel::AdvanceCommitIndex { new_commit_index: n }, s, s2, c, sent),
    ensures n <= s.log.len(), s2.commit_index == n, s2.log == s.log, sent.len() == 0,
{
}

} // verus!
