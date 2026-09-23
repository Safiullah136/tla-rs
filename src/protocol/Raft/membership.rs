//! [A9] Membership (single-server changes): the quantified guards and the
//! two membership actions. Separate from raft.rs because the transpiler
//! parses that file whole and its parser takes no `#[trigger]`; the
//! quantifier-free helpers (`majority`, `apply_change`, `conf_entry_at`,
//! the quorum predicates) stay in raft.rs where the transpiled bodies need
//! them. Design: docs/ghost-log/spec/raft-spec.md section 7.
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use vstd::prelude::*;

verus! {

    /// No configuration entry in the index interval (lo, hi].
    pub open spec fn no_conf_entry_in(s: LState, lo: int, hi: int) -> bool {
        forall |i: int| lo < i <= hi && i <= s.log.len() ==> !#[trigger] conf_entry_at(s, i)
    }

    /// Every configuration entry of the log has been applied (raft-rs:
    /// `pending_conf_index <= applied` at the leader, the guard of a new
    /// proposal).
    pub open spec fn confs_applied(s: LState) -> bool {
        no_conf_entry_in(s, s.conf_index, s.log.len() as int)
    }

    /// No committed configuration entry is waiting to be applied (raft-rs
    /// `hup`: `has_unapplied_conf_changes` refuses the campaign otherwise).
    pub open spec fn committed_confs_applied(s: LState) -> bool {
        no_conf_entry_in(s, s.conf_index, s.commit_index)
    }

    /// The election guards (raft-rs `hup`): the node is a voter of its applied
    /// configuration (`promotable`), and no committed configuration entry is
    /// waiting to be applied. Attached at the LNextAtomic disjunct level.
    pub open spec fn timeout_ok(s: LState, c: LConstants) -> bool {
        &&& s.config.contains(c.my_id)
        &&& committed_confs_applied(s)
    }

    /// [A9] The leader proposes a membership change: one entry carrying the
    /// change (raft-rs `step_leader` MsgPropose with an EntryConfChange).
    /// Guards (raft-rs `check_conf_change_proposals`): the previous change is
    /// applied (`pending_conf_index <= applied`), which, since
    /// `become_leader` sets `pending_conf_index` to its last index, also
    /// means the leader's own no-op of this term is committed (Ongaro's
    /// single-server fix: a leader commits an entry of its term before it
    /// changes the configuration).
    // Refinement-target only (not transpiled).
    pub open spec fn LProposeConfChange(
        s: LState, s_: LState, c: LConstants, change: LConfChange, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& !(change is NoChange)
        &&& (change is AddVoter ==> c.servers.contains(change->AddVoter_node))   // a server of the cluster
        &&& confs_applied(s)
        // raft-rs does not wait for an entry of its own term to be committed
        // (`pending_conf_index` is the last index BEFORE the term's no-op); the
        // safety proof needs only `confs_applied` (the previous configuration
        // entry is applied, hence committed), so the spec asks no more.
        &&& s_ == (LState {
            log: s.log.push(LLogEntry { term: s.current_term, value: 0int, change: change }),
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// [A9] The leader's replication table after a change: a node leaving the
    /// configuration, or joining it afresh, is forgotten (raft-rs `apply_conf`
    /// drops the removed node's Progress and creates a fresh one, matched 0,
    /// for a node it did not track); a node already in the configuration
    /// keeps its entry. Safe: the table only shrinks.
    // Opaque: the apply action's frame is compared as a term everywhere except where the
    // table is read (`MatchIndexFromResponses`'s induction, the port's `apply_conf_change`).
    #[verifier::opaque]
    pub open spec fn match_after_change(m: Map<u64, u64>, config: Set<int>, change: LConfChange) -> Map<u64, u64> {
        match change {
            LConfChange::NoChange => m,
            LConfChange::AddVoter { node } => if config.contains(node) { m } else { m.remove(node as u64) },
            LConfChange::RemoveVoter { node } => m.remove(node as u64),
        }
    }

    /// [A9] The host applies the next committed configuration entry
    /// (raft-rs `apply_conf_change`, called by the application in log order
    /// as it applies committed entries): the applied configuration becomes
    /// the entry's, at every role (a leader that removes itself stays leader:
    /// raft-rs `post_conf_change`).
    // Refinement-target only (not transpiled).
    pub open spec fn LApplyConfChange(
        s: LState, s_: LState, c: LConstants, i: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.conf_index < i <= s.commit_index
        &&& conf_entry_at(s, i)
        &&& no_conf_entry_in(s, s.conf_index, i - 1)
        &&& (s.conf_index == 0 ==> s.config == c.init_config)   // the configuration has been loaded (raft-rs: at construction)
        &&& s_ == (LState {
            config: apply_change(s.config, s.log[i - 1].change),
            conf_index: i,
            match_index: match_after_change(s.match_index, s.config, s.log[i - 1].change),
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }
}
