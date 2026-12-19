//! [A16] The coupling of the raft-rs port: the handler-boundary invariant `inv` in the
//! framework's shape. The ghost log replays to the state view (`coupled`); the closed
//! prefix refines the spec (`log_inv`, the library's); the log is fully closed, well
//! formed and routed; the ghost constants agree with the configuration (`c_bound`); the
//! gate holds (`scope.rs`); every queued message and every read output is on record
//! (`bindings.rs`); every `Ready` mark carries a certificate (`certs_ok`, `certs.rs`);
//! and the structural `wf` of the data structures (with each structure). The role
//! clause `role_inv` and the snapshot predicates are the clauses the views need.
//! Spec functions only. Port-owned. The index: `docs/ghost-log/raftrs/audit-surface.md`.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, log_inv, fully_closed, wf as log_wf, routed, seg_state, seg_trigger, group_trigger, log_grows, dangling_opener, is_opener, last_boundary};
use crate::protocol::ghost_log_outputs as core;
use crate::protocol::ghost_log_outputs::Witness;
use crate::ports::raftrs::eraftpb::{Message, MessageType, ConfState, Snapshot, Entry, EntryType, ConfChange, ConfChangeV2, ConfChangeSingle, ConfChangeType, ConfChangeTransition};
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX, INVALID_ID};
use crate::ports::raftrs::storage::Storage;
use crate::ports::raftrs::read_only::ReadState;
use crate::ports::raftrs::ProgressState;
use super::views::*;
use super::scope::*;
use super::bindings::*;

verus! {

/// [A10] A configuration (raft-rs `ConfState`) is the one a log prefix yields (the
/// spec's `prefix_config`), with every id in the universe (the static index space).
pub open spec fn conf_state_matches(u: Set<u64>, c: LConstants, cs: ConfState, prefix: Seq<LLogEntry>) -> bool {
    &&& cs.voters@.to_set().subset_of(u)
    &&& cs.voters_outgoing@.to_set().subset_of(u)
    &&& cs.learners@.to_set().subset_of(u)
    &&& cs.learners_next@.to_set().subset_of(u)
    &&& idx_view(u, cs.voters@.to_set()) == prefix_config(c, prefix).0
    &&& idx_view(u, cs.voters_outgoing@.to_set()) == prefix_config(c, prefix).1
}

/// [A10 B40] A snapshot as the boundary admits it (`step_pre` for MsgSnapshot,
/// the gate for a pending one): the wire half (`snapshot_ok_wire`, decided by
/// `valid_incoming`) and the ghost half (`snapshot_ok_ghost`, the caller's:
/// the composition instantiates it from the sender's log).
pub open spec fn snapshot_ok(u: Set<u64>, c: LConstants, s: Snapshot) -> bool {
    &&& snapshot_ok_wire(s)
    &&& snapshot_ok_ghost(u, c, s)
}

/// [A10 B40] What the wire says of a snapshot: a real position with a real term
/// (a leader's entries have terms from 1), room for `+ 1`, and a configuration.
pub open spec fn snapshot_ok_wire(s: Snapshot) -> bool {
    &&& s.spec_metadata().index >= 1
    &&& s.spec_metadata().index < u64::MAX
    &&& s.spec_metadata().term >= 1
    &&& s.spec_metadata().conf_state is Some
}

/// [A10 B40] What only the sender knows of a snapshot: its ghost prefix describes
/// it (`prefix_ok`), its configuration is the prefix's and has a shape raft-rs's
/// `Changer` restores (`cs_shape_ok`).
pub open spec fn snapshot_ok_ghost(u: Set<u64>, c: LConstants, s: Snapshot) -> bool {
    &&& s.prefix_ok()
    &&& s.spec_metadata().conf_state is Some ==> {
        &&& conf_state_matches(u, c, s.spec_metadata().conf_state.unwrap(), s.prefix@)
        &&& cs_shape_ok(s.spec_metadata().conf_state.unwrap())
    }
}

/// [A9] No configuration entry in the index interval (lo, hi] of a log
/// (the spec's `no_conf_entry_in`, on the log alone: what the gate states,
/// so that a write to any other field leaves it untouched).
pub open spec fn log_conf_free(log: Seq<LLogEntry>, lo: int, hi: int) -> bool {
    forall|i: int| lo < i <= hi && 1 <= i <= log.len() ==> (#[trigger] log[i - 1]).change is NoChange
}

impl<T: Storage> Raft<T> {
    /// Coupling: the ghost log replays to the state view.
    pub open spec fn coupled(&self) -> bool {
        replay(self.log@@) == self.state_view()
    }

    /// The ghost constants agree with the configuration: this node's id,
    /// the voter set, and the majority threshold (`util::majority`).
    pub open spec fn c_bound(&self) -> bool {
        &&& self.c@.my_id == rank(self.universe(), self.r.id)
        &&& self.c@.servers == Set::<int>::range(0, self.universe().len() as int)
        // [A9] the universe is the initial configuration
        &&& self.c@.init_config == idx_view(self.universe(), self.universe())
    }

    // ---------------------------------------------------------------
    // [StateMatch] The ties: what connects the fields `state_view` reads from the replay to the code
    // (`theory/contract-framework.md` §8.4). One per `[replay]` or `[mixed]` field, in the view's order; each takes
    // the spec state (the node invariant passes `replay(self.log@@)`).
    // ---------------------------------------------------------------

    /// - the compacted positions (replay). when: -; relation: true. reason: the code holds no entry there (A23 proves
    ///   that a compaction keeps the view, `compact.rs`; no clause compares the positions with the code).
    /// - a pending snapshot's ghost prefix (msg): `snapshot_ok`, the snapshot the boundary admitted (the prefix's
    ///   length is the snapshot's index, its last term and configuration the metadata's). when: a snapshot is
    ///   pending; relation: eq (length, last term, configuration).
    pub open spec fn tie_log(&self, s: LState) -> bool {
        self.r.raft_log.unstable.snapshot is Some ==> snapshot_ok(self.universe(), self.c@, self.r.raft_log.unstable.snapshot.unwrap())
    }

    /// - the tracker's votes (pre-audit V1). when: Candidate; relation: eq.
    /// - empty: outside a candidacy the tally is empty (the spec only fills it from Timeout; StepDown / LoseElection
    ///   clear it), what lets a pre-candidate's unmarked tally leave no ghost trace (A7). when: Follower,
    ///   PreCandidate; relation: eq.
    pub open spec fn tie_votes_granted(&self, s: LState) -> bool {
        &&& self.r.state == StateRole::Candidate ==> s.votes_granted == self.votes_view()
        &&& (self.r.state == StateRole::Follower || self.r.state == StateRole::PreCandidate) ==> s.votes_granted == Set::<int>::empty()
    }

    /// The tracker's match table (pre-audit V2). when: Leader; relation: eq.
    pub open spec fn tie_match_index(&self, s: LState) -> bool {
        self.r.state == StateRole::Leader ==> s.match_index == self.match_view()
    }

    /// when: -; relation: true. reason: the spec writes `next_index` when one of three actions closes and reads it in
    /// no guard, while raft-rs moves `next_idx` at every send and probe: no clause connects them.
    pub open spec fn tie_next_index(&self, s: LState) -> bool { true }

    /// - empty: reads are answered by a leader only, and every other transition resets the read bookkeeping (A8).
    ///   when: not Leader; relation: eq.
    /// - `served_ids_in`: the answered contexts name ids the leader assigned (fix F9). when: always; relation: bound.
    pub open spec fn tie_served_ctxs(&self, s: LState) -> bool {
        &&& self.r.state != StateRole::Leader ==> s.served_ctxs == Set::<int>::empty()
        &&& self.served_ids_in(s)
    }

    /// - the applied configuration index is a committed position (A9). when: always; relation: bound.
    /// - every configuration entry up to the applied cursor, or up to the snapshot the log was last restored from,
    ///   has been applied (A9, A10). when: always; relation: window.
    /// - until the first configuration entry is applied, the configuration is the initial one, and stable (A9-2).
    ///   when: `conf_index == 0`; relation: eq.
    /// Named here, held elsewhere: the gate's `no-unapplied-conf-at-candidate` (`gate_role`), which holds between
    /// role changes only.
    pub open spec fn tie_conf_index(&self, s: LState) -> bool {
        &&& 0 <= s.conf_index <= self.r.raft_log.committed
        &&& log_conf_free(self.log_view(), s.conf_index, self.conf_applied_floor())
        &&& (s.conf_index == 0 ==> self.voters() == self.universe() && self.prs.conf.voters.outgoing_view() == Set::<u64>::empty())
    }

    /// The ties, together: all the node invariant says of the replay's fields against the code.
    pub open spec fn replay_fields_inv(&self, s: LState) -> bool {
        &&& self.tie_log(s)
        &&& self.tie_votes_granted(s)
        &&& self.tie_match_index(s)
        &&& self.tie_next_index(s)
        &&& self.tie_served_ctxs(s)
        &&& self.tie_conf_index(s)
    }

    /// The ties that do not depend on the role. raft-rs's inner mutators (`reset`, `become_*`) keep them while a role
    /// change is half done and the role's ties are broken, so the role-independent core of the invariant
    /// (`inv_core`) carries these two by this name; `replay_fields_inv` has them with the rest.
    pub open spec fn replay_fields_core(&self, s: LState) -> bool {
        &&& self.tie_log(s)
        &&& self.tie_conf_index(s)
    }

    /// The ties (`replay_fields_inv` at the replay), and one clause of the code alone: reads are queued at the
    /// leader only (A8). The name is older than the format: it held the role-dependent ties only.
    pub open spec fn role_inv(&self) -> bool {
        &&& self.replay_fields_inv(replay(self.log@@))
        &&& self.r.state != StateRole::Leader ==> self.r.read_only.len() == 0
    }

    /// [A10] The position up to which every configuration entry is applied: the
    /// applied cursor, or the snapshot the log was last restored from when the host
    /// has not yet applied it (raft-rs's `hup` scans from a pending snapshot's index:
    /// a snapshot carries its configuration, `restore` installs it).
    pub open spec fn conf_applied_floor(&self) -> int {
        let a = self.r.raft_log.applied as int;
        let f = self.r.raft_log.spec_first_index() - 1;
        if a >= f { a } else { f }
    }

    /// Every `Ready` mark of the log carries a certificate (`certs_ok_of`, opaque).
    /// What a crash leaves is the durable one (`durable_cert`); a restart resumes
    /// from it (`new_from_store`).
    pub open spec fn certs_ok(&self) -> bool {
        &&& crate::ports::raftrs::certs::certs_ok_of(self.c@, self.universe(), self.log@@)
        // [fix F10] (B45, T1) and the term and vote the Readies carried, and no append or snapshot sent to itself
        &&& crate::ports::raftrs::certs::b45_log_ok(self.log@@, self.c@.my_id, self.tv.term, self.tv.vote, self.tv.pending)
        // [B45, R2' (e)] and what each commit counted the leader for
        &&& crate::ports::raftrs::certs::commits_ok(self.log@@, self.c@)
    }

    /// The mid-action invariant: everything `inv` says except that the log
    /// is fully closed. What the port's inner mutators (reset, become_*)
    /// require and preserve while a segment is open.
    pub open spec fn inv_mid(&self) -> bool {
        &&& self.inv_mid_sans_promotable()
        &&& self.promotable_ok()
    }

    /// [A9] `inv_mid` without `promotable_ok`: what `apply_conf_change` has after the
    /// progress table changed and before `post_conf_change` sets `promotable` from it.
    pub open spec fn inv_mid_sans_promotable(&self) -> bool {
        &&& self.wf_sans_promotable()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& self.wire_ok()
        &&& self.hlog_inv()
        &&& log_wf(self.log@@)
        &&& routed(self.log@@)
        &&& self.certs_ok() // [A11]
        &&& self.read_outs_ok() // [A13 F2]
    }

    /// The handler-boundary invariant. Deliberately broken mid-action
    /// (an open segment); re-established at every `close_seg`.
    pub open spec fn inv(&self) -> bool {
        &&& self.inv_mid()
        &&& fully_closed(self.log@@)
    }
}

} // verus!
