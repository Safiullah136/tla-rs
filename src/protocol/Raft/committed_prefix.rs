//! [A23] The committed prefix of the replayed log is stable. A `Set(RaftLog, v)` record
//! replaces the whole log field, so that the ghost log only grows says nothing about the
//! replayed spec log. What keeps a committed position is the specification itself: every
//! action but one leaves the log below the commit index alone (the follower's append
//! truncates only at or above it: `truncate_ok`, a local guard), and the commit index
//! never moves back. The one exception is `LInstallSnapshot` replacing the log by a
//! snapshot's prefix: then the log is that prefix, a statement of its own.
//! Lifted from one action to any growth of a refining ghost log
//! (`theorem_committed_prefix_kept`). Proof only.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::ghost_log::{Entry, RaftP, ActionLabel, action_holds, replay, log_inv, fully_closed, log_grows};
use crate::protocol::ghost_log_core as core;

verus! {

/// From `s` to `s_` the commit index did not move back and every committed position
/// of the log kept its entry.
pub open spec fn prefix_kept(s: LState, s_: LState) -> bool {
    &&& s.commit_index <= s_.commit_index
    &&& forall|k: int| 0 <= k < s.commit_index && k < s.log.len() ==> k < s_.log.len() && (#[trigger] s_.log[k]) == s.log[k]
}

/// The state's log starts with a snapshot's prefix, all of it committed.
pub open spec fn holds_prefix(s: LState, index: int, prefix: Seq<LLogEntry>) -> bool {
    &&& prefix.len() == index
    &&& index <= s.commit_index
    &&& index <= s.log.len()
    &&& s.log.take(index) == prefix
}

/// The record at `j` closes an installed snapshot whose prefix the state `s` holds.
pub open spec fn install_at(l: Seq<Entry>, j: int, s: LState) -> bool {
    match l[j] {
        Entry::Close(ActionLabel::InstallSnapshot { term, index, snap_term, prefix }) => holds_prefix(s, index, prefix),
        _ => false,
    }
}

/// Between the logs `l1` and `l2` a snapshot was installed whose prefix the state `s` holds.
pub open spec fn installed_after(l1: Seq<Entry>, l2: Seq<Entry>, s: LState) -> bool {
    exists|j: int| l1.len() <= j < l2.len() && #[trigger] install_at(l2, j, s)
}

/// One action keeps the committed prefix, or it is an installed snapshot and the log
/// then starts with the snapshot's prefix. From the actions' local conditions alone.
pub proof fn lemma_action_keeps_committed(label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>)
    requires action_holds(label, s, s_, c, sent),
    ensures
        prefix_kept(s, s_) || match label {
            ActionLabel::InstallSnapshot { term, index, snap_term, prefix } => holds_prefix(s_, index, prefix),
            _ => false,
        },
{
    match label {
        ActionLabel::InstallSnapshot { term, index, snap_term, prefix } => {
            if s_.log != s.log {
                assert(s_.log == prefix);
                assert(s_.log.take(index) =~= prefix);
            }
        }
        _ => {}
    }
}

/// A kept committed prefix keeps a held snapshot prefix.
pub proof fn lemma_kept_keeps_prefix(s: LState, s_: LState, index: int, prefix: Seq<LLogEntry>)
    requires holds_prefix(s, index, prefix), prefix_kept(s, s_),
    ensures holds_prefix(s_, index, prefix),
{
    if index > 0 {
        assert(s_.log[index - 1] == s.log[index - 1]); // the last committed position: the new log reaches it
    }
    assert forall|k: int| 0 <= k < index implies s_.log.take(index)[k] == #[trigger] prefix[k] by {
        assert(s.log.take(index)[k] == s.log[k]);
        assert(s_.log[k] == s.log[k]);
    }
    assert(s_.log.take(index) =~= prefix);
}

/// [A23, F3] Across any growth of a ghost log whose closed segments are actions, the
/// committed prefix of the replayed log is kept, or a snapshot was installed in between
/// and the replayed log starts with its prefix.
pub proof fn theorem_committed_prefix_kept(l1: Seq<Entry>, l2: Seq<Entry>, c: LConstants)
    requires fully_closed(l1), fully_closed(l2), log_grows(l1, l2), log_inv(l2, c),
    ensures prefix_kept(replay(l1), replay(l2)) || installed_after(l1, l2, replay(l2)),
    decreases l2.len(),
{
    let n = l2.len() as int;
    if n == l1.len() {
        assert(l2 =~= l1);
    } else {
        let p = l2.drop_last();
        let e = l2.last();
        assert(l2 =~= p.push(e));
        assert(l2.take(n) =~= l2);
        assert(p.take(l1.len() as int) =~= l2.take(l1.len() as int));
        assert(core::log_grows::<RaftP>(l1, p));
        core::lemma_last_boundary_is_boundary::<RaftP>(p);
        if core::is_close(e) {
            let i = core::last_boundary::<RaftP>(p);
            let q = l2.take(i);
            assert(q =~= p.take(i));
            core::lemma_closed_prefix_le_last_boundary::<RaftP>(l1, p);
            core::lemma_last_boundary_take_closed::<RaftP>(p);
            assert(q.take(l1.len() as int) =~= l2.take(l1.len() as int));
            core::lemma_refines_restrict::<RaftP>(l2, i, c);
            assert(q.take(i) =~= q);
            theorem_committed_prefix_kept(l1, q, c);
            // the last segment is one action
            core::lemma_is_boundary_push::<RaftP>(p, e, i);
            core::lemma_no_close_after_last_boundary::<RaftP>(p);
            assert forall|k: int| i <= k < n - 1 implies !core::is_close(#[trigger] l2[k]) by { assert(l2[k] == p[k]); }
            assert(core::adjacent_boundaries::<RaftP>(l2, i, n));
            assert(core::segment_refines::<RaftP>(l2, i, n, c)) by {
                reveal(core::refines_from);
            }
            let label = core::close_label::<RaftP>(l2[n - 1]);
            let sq = replay(q);
            let s2 = replay(l2);
            lemma_action_keeps_committed(label, sq, s2, c, core::sends_between::<RaftP>(l2, i, n));
            if prefix_kept(sq, s2) {
                if !prefix_kept(replay(l1), sq) {
                    let j = choose|j: int| l1.len() <= j < q.len() && #[trigger] install_at(q, j, sq);
                    assert(l2[j] == q[j]);
                    match q[j] {
                        Entry::Close(ActionLabel::InstallSnapshot { term, index, snap_term, prefix }) => {
                            lemma_kept_keeps_prefix(sq, s2, index, prefix);
                        }
                        _ => {}
                    }
                    assert(install_at(l2, j, s2));
                }
            } else {
                assert(install_at(l2, n - 1, s2));
            }
        } else {
            // a mark at a boundary: no state, no segment
            assert(core::is_mark(e) && core::last_boundary::<RaftP>(p) == n - 1);
            core::lemma_replay_push_passive::<RaftP>(p, e);
            core::lemma_refines_restrict::<RaftP>(l2, n - 1, c);
            assert(l2.take(n - 1) =~= p);
            assert(p.take(n - 1) =~= p);
            theorem_committed_prefix_kept(l1, p, c);
            if !prefix_kept(replay(l1), replay(p)) {
                let j = choose|j: int| l1.len() <= j < p.len() && #[trigger] install_at(p, j, replay(p));
                assert(l2[j] == p[j]);
                assert(install_at(l2, j, replay(l2)));
            }
        }
    }
}

} // verus!
