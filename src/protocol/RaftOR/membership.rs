//! [A9] Membership (single-server changes): the quantified guards and the
//! two membership actions. Separate from raft.rs because the transpiler
//! parses that file whole and its parser takes no `#[trigger]`; the
//! quantifier-free helpers (`majority`, `apply_change`, `conf_entry_at`,
//! the quorum predicates) stay in raft.rs where the transpiled bodies need
//! them. Design: docs/ghost-log/spec/raft-spec.md section 7.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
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
        // [A9-2] a voter of either half (raft-rs `JointConfig::contains`); [S9, RaftOR] at commit only: openraft lets a
        // voter of its committed membership campaign too (`is_voter_in_effective_or_committed`), and no theorem needs it
        &&& (!c.conf_eager ==> voters_of(s).contains(c.my_id))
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
        &&& change_in_universe(c, change)   // the nodes named are servers of the cluster
        // [A9-2] a change the changer accepts against the applied configuration
        // (raft-rs `check_conf_change_proposals` turns any other into an empty entry)
        &&& change_legal(s.config, s.outgoing, change)
        &&& confs_applied(s)
        // [S9, RaftOR] the active (parent) configuration entry is committed (raft-rs: its
        // applied entry always is), and an eager entry either only adds constraints to the
        // parent's quorums or comes after an entry of the leader's own term is committed
        // (Ongaro's barrier); see openraft-spec.md S9 part 1
        // [S9 §4f] openraft's `ensure_committed`: the active entry is the known-committed one (inferred
        // by the leader discipline, not necessarily within the local commit index)
        &&& (s.conf_index <= s.commit_index || (c.conf_eager && s.conf_committed == s.conf_index))
        &&& (c.conf_eager ==>
                quorum_refines(config_after(s.config, s.outgoing, change), outgoing_after(s.config, s.outgoing, change), s.config, s.outgoing)
                || committed_at_current_term_of(s))
        // raft-rs does not wait for an entry of its own term to be committed
        // (`pending_conf_index` is the last index BEFORE the term's no-op); the
        // safety proof needs only `confs_applied` (the previous configuration
        // entry is applied, hence committed), so the spec asks no more.
        &&& s_ == (LState {
            log: s.log.push(LLogEntry { term: s.current_term, value: 0int, change: change }),
            accepted: s.log.len() as int + 1,   // [S6] the leader accepts its own entry
            durable_len: s.durable_len,   // [S8] not yet durable (LFlush)
            // [S9, RaftOR] in the eager discipline the leader switches at once
            config: if c.conf_eager { config_after(s.config, s.outgoing, change) } else { s.config },
            outgoing: if c.conf_eager { outgoing_after(s.config, s.outgoing, change) } else { s.outgoing },
            conf_index: if c.conf_eager { s.log.len() as int + 1 } else { s.conf_index },
            conf_committed: if c.conf_eager { s.conf_index } else { s.conf_committed },   // [S9 §4f] the parent is known committed
            ..s
        })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// [A9] The leader's replication table after a change: a table that keeps
    /// some of the old entries, unchanged, and nothing else (raft-rs
    /// `apply_conf` drops a removed node's Progress, keeps an outgoing or
    /// demoted node's, and creates a fresh one, matched 0 -- which the view
    /// does not show -- for a node it did not track). Safe: the table only
    /// shrinks, so every entry is still backed by a response.
    pub open spec fn match_shrunk(m_: Map<u64, u64>, m: Map<u64, u64>) -> bool {
        forall |k: u64| #[trigger] m_.contains_key(k) ==> m.contains_key(k) && m_[k] == m[k]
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
        &&& (s.conf_index == 0 ==> s.config == c.init_config && stable(s.outgoing))   // the configuration has been loaded (raft-rs: at construction)
        &&& s_ == (LState {
            config: config_after(s.config, s.outgoing, s.log[i - 1].change),
            outgoing: outgoing_after(s.config, s.outgoing, s.log[i - 1].change),
            conf_index: i,
            match_index: s_.match_index,
            ..s
        })
        &&& match_shrunk(s_.match_index, s.match_index)
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }
}
