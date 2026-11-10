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
        replay(self.log@) == self.state_view()
    }

    /// The ghost constants agree with the configuration: this node's id,
    /// the voter set, and the majority threshold (`util::majority`).
    pub open spec fn c_bound(&self) -> bool {
        &&& self.c@.my_id == rank(self.universe(), self.r.id)
        &&& self.c@.servers == Set::<int>::range(0, self.universe().len() as int)
        // [A9] the universe is the initial configuration
        &&& self.c@.init_config == idx_view(self.universe(), self.universe())
    }

    /// The ghost shadows agree with the tracker in the role that reads them
    /// (pre-audit V1/V2): a candidate's votes and a leader's match table.
    /// In the other roles the shadows are frozen at what the spec's own
    /// transitions left (`reset` sets votes to {} or {self}, match to {}).
    pub open spec fn role_inv(&self) -> bool {
        &&& self.r.state == StateRole::Candidate ==> self.votes_g() == self.votes_view()
        &&& self.r.state == StateRole::Leader ==> self.match_g() == self.match_view()
        // [A7] outside a candidacy the tally is empty (the spec only fills it from
        // Timeout; StepDown / LoseElection clear it): what lets a pre-candidate's
        // unmarked tally leave no ghost trace
        &&& (self.r.state == StateRole::Follower || self.r.state == StateRole::PreCandidate) ==> self.votes_g() == Set::<int>::empty()
        // [A8] reads are queued at the leader only; every other transition resets
        // the read bookkeeping (raft-rs `reset`), and the spec clears it there
        &&& self.r.state != StateRole::Leader ==> self.r.read_only.len() == 0 && self.served_g() == Set::<int>::empty()
        // [fix F9] the answered contexts name ids the leader assigned
        &&& self.served_ids_ok()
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
        &&& crate::ports::raftrs::certs::certs_ok_of(self.c@, self.universe(), self.log@)
        // [fix F10] (B45, T1) and the term and vote the Readies carried, and no append or snapshot sent to itself
        &&& crate::ports::raftrs::certs::b45_log_ok(self.log@, self.c@.my_id, self.tv.term, self.tv.vote, self.tv.pending)
        // [B45, R2' (e)] and what each commit counted the leader for
        &&& crate::ports::raftrs::certs::commits_ok(self.log@, self.c@)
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
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& self.certs_ok() // [A11]
        &&& self.read_outs_ok() // [A13 F2]
    }

    /// The handler-boundary invariant. Deliberately broken mid-action
    /// (an open segment); re-established at every `close_seg`.
    pub open spec fn inv(&self) -> bool {
        &&& self.inv_mid()
        &&& fully_closed(self.log@)
    }
}

} // verus!
