//! Port of raft-rs `src/raw_node.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2015 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! The raw node of the raft module.
//!
//! This module contains the value types for the node and it's connection to other
//! nodes but not the raft consensus itself. Generally, you'll interact with the
//! RawNode first and use it to access the inner workings of the consensus protocol.

use std::collections::VecDeque; // [port, T3] `mem::take` → `shims::take_vec`

use crate::ports::raftrs::shims::raft_proto::protocompat::*;
use crate::ports::raftrs::shims::raft_proto::ConfChangeI;
use crate::ports::raftrs::shims::slog::Logger;

use crate::ports::raftrs::eraftpb::{ConfChangeV2, ConfState, Entry, EntryType, HardState, Message, MessageType, Snapshot};
use crate::ports::raftrs::errors::{Error, Result};
use crate::ports::raftrs::read_only::ReadState;
use crate::ports::raftrs::{config::Config, StateRole, INVALID_ID};
use crate::ports::raftrs::{storage::GetEntriesFor, GetEntriesContext, Raft, SoftState, Status, Storage};

use crate::ports::raftrs::shims::slog::info;

use vstd::prelude::*;
use crate::protocol::Raft::ghost_log::Entry as GhostEntry;
use crate::protocol::Raft::ghost_log::fully_closed;
use crate::ports::raftrs::coupling::idx_view;
use crate::protocol::Raft::types::LConstants;
use crate::ports::raftrs::coupling::rank;
// [A11] the restart constructor's ghost log
use crate::protocol::Raft::ghost_log::{replay, LogField, LogValue, ActionLabel, lemma_seg_open, lemma_routed_push_non_close, lemma_no_send_entries, last_boundary, seg_state, seg_sends, seg_dsts_ok};
use crate::protocol::Raft::types::{LState, LLogEntry, LReadReq, LServerRole};
use crate::protocol::Raft::raft::LStepAside;
use crate::ports::raftrs::coupling::{Cert, cs_shape_ok, log_conf_free};
use crate::ports::raftrs::raft::RaftCore; // [0b-0] named in the advance contracts

// [A19] `step_contract!`, the step template: `surface/step.rs` (in scope by `#[macro_use]`)

verus! {


broadcast use crate::ports::raftrs::surface::bindings::lemma_sent_step, crate::ports::raftrs::surface::bindings::lemma_recv_step, crate::ports::raftrs::surface::bindings::lemma_recv_step_none, // [8.6] the steps' two halves against the log, from `wf` and the core's `recvs_of`
    crate::ports::raftrs::raft_log::RaftLog::lemma_view_idem, // [A14 H3] the view over a view is the view
    crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, // [port, T7] the hasher's validity axiom
    crate::ports::raftrs::certs::lemma_certs_push_auto, // [A11] a push keeps the persistence chain
    crate::ports::raftrs::certs::lemma_marks_kept_push_auto, // [A14 H2] and the last certificate
    crate::ports::raftrs::certs::lemma_b45_push_auto, // [fix F10] (B45, T1) and the Readies' term and vote, and no send to itself
    crate::ports::raftrs::certs::lemma_record_marked_grow, // [B45, R2' (c)] and every Ready record's mark
    crate::ports::raftrs::certs::lemma_persisted_ok_grow, // [B45, R2' (P3)] and what a leader's persisted index rests on
    crate::ports::raftrs::certs::lemma_persisted_ok_push_auto, // [B45, R2' (P3)] (a push)
    crate::ports::raftrs::certs::lemma_commits_push_auto, // [B45, R2' (e)] and the commits' witnesses
    crate::ports::raftrs::outputs::lemma_read_outs_push_auto, // [A13 F2] and every read output's witness
    crate::protocol::Raft::ghost_log::group_log_grows, // [A19] the log-growth rules of the step template
    crate::ports::raftrs::outputs::lemma_sent_ok_grow_auto, // [A19] and IOMatch's send half through them
    crate::ports::raftrs::outputs::lemma_delivered_ok_grow, // [A26-1] and the application channel
    crate::ports::raftrs::outputs::lemma_stored_ok_grow, // [A26-3] and the persistence channel
    crate::ports::raftrs::outputs::lemma_reported_ok_grow, // [A26-3b] and the host's reports
    crate::ports::raftrs::outputs::group_recvs, // [A19] and its receive half
    crate::ports::raftrs::outputs::lemma_recvd_ok_grow, // [A19] a step handed no message
    crate::ports::raftrs::outputs::lemma_recvd_ok_step, // [A19] `step(m)`
    crate::ports::raftrs::outputs::lemma_recvd_ok_more, // [A19] `step(m)` that records nothing
    crate::protocol::ghost_log_exec::group_grows; // [A20-2] the I/O records only grow

// [port, A2] the alias lives inside verus! (signatures below use it)
#[cfg(feature = "protobuf-codec")]
type Bytes = bytes::Bytes;
#[cfg(not(feature = "protobuf-codec"))]
type Bytes = crate::ports::raftrs::eraftpb::Bytes; // [port, T2] reference-counted payload (see eraftpb.rs)

/// Represents a Peer node in the cluster.

#[derive(Debug, Default)]
pub struct Peer {
    /// The ID of the peer.
    pub id: u64,
    /// If there is context associated with the peer (like connection information), it can be
    /// serialized and stored here.
    pub context: Option<Vec<u8>>,
}

/// The status of the snapshot.
#[derive(Debug, PartialEq, Eq, Copy, Clone)]
pub enum SnapshotStatus {
    /// Represents that the snapshot is finished being created.
    Finish,
    /// Indicates that the snapshot failed to build or is not ready.
    Failure,
}

/// Checks if certain message type should be used internally.
pub fn is_local_msg(t: MessageType) -> bool {
    matches!(
        t,
        MessageType::MsgHup
            | MessageType::MsgBeat
            | MessageType::MsgUnreachable
            | MessageType::MsgSnapStatus
            | MessageType::MsgCheckQuorum
    )
}

/// [A3] The first-submission gate for API entry points: `report_snapshot`,
/// `transfer_leader` and `read_index` step messages of gated types
/// (`gated_msg_type_spec`, refused at the network boundary by
/// `step_checked`). They have no verified caller; the host contract keeps
/// them unreachable (audit section 3).
pub open spec fn outside_gate() -> bool {
    false
}

fn is_response_msg(t: MessageType) -> (r: bool)
    ensures r == crate::ports::raftrs::raft::is_response_msg_spec(t),
{
    matches!(
        t,
        MessageType::MsgAppendResponse
            | MessageType::MsgRequestVoteResponse
            | MessageType::MsgHeartbeatResponse
            | MessageType::MsgUnreachable
            | MessageType::MsgRequestPreVoteResponse
    )
}

/// For a given snapshot, determine if it's empty or not.
#[deprecated(since = "0.6.0", note = "Please use `Snapshot::is_empty` instead")]
pub fn is_empty_snap(s: &Snapshot) -> bool {
    s.is_empty()
}

/// Ready encapsulates the entries and messages that are ready to read,
/// be saved to stable storage, committed or sent to other peers.
#[derive(Debug, PartialEq)] // [port, T9] `Default` hand-written below (derived `Default` is external to Verus)
pub struct Ready {
    number: u64,

    ss: Option<SoftState>,

    hs: Option<HardState>,

    read_states: Vec<ReadState>,

    entries: Vec<Entry>,

    snapshot: Snapshot,

    is_persisted_msg: bool,

    light: LightReady,

    must_sync: bool,
}

impl Default for Ready {
    fn default() -> (out: Ready)
        ensures out.spec_read_states().len() == 0, // [A13 F2]
            out.spec_hs() is None, // [A26-3] no hard state unless `ready` sets one
    {
        Ready {
            number: 0,
            ss: None,
            hs: None,
            read_states: Vec::new(),
            entries: Vec::new(),
            snapshot: Snapshot::default(),
            is_persisted_msg: false,
            light: LightReady::default(),
            must_sync: false,
        }
    }
}

impl Default for ReadyRecord {
    fn default() -> (out: ReadyRecord)
        ensures out.number == 0, out.last_entry is None, out.snapshot is None,
    {
        ReadyRecord { number: 0, last_entry: None, snapshot: None }
    }
}

impl Default for LightReady {
    fn default() -> (out: LightReady)
        ensures out.spec_messages().len() == 0,
    {
        LightReady { commit_index: None, committed_entries: Vec::new(), messages: Vec::new() }
    }
}

impl Ready {
    /// [0b-0] The fields `ready_matches` reads (the struct's fields stay private).
    pub closed spec fn spec_number(&self) -> u64 { self.number }
    pub closed spec fn spec_hs(&self) -> Option<HardState> { self.hs }
    /// [A11] the messages this Ready hands out (its `LightReady`'s)
    pub closed spec fn spec_light_messages(&self) -> Seq<Message> { self.light.messages@ }
    /// [A13 F2] the read outputs this Ready hands out
    pub closed spec fn spec_read_states(&self) -> Seq<ReadState> { self.read_states@ }
    /// [A26-3b] what this Ready hands out to persist: the entries and the snapshot
    pub closed spec fn spec_entries(&self) -> Seq<Entry> { self.entries@ }
    pub closed spec fn spec_snapshot(&self) -> Snapshot { self.snapshot }

    /// The number of current Ready.
    /// It is used for identifying the different Ready and ReadyRecord.
    #[inline]
    pub fn number(&self) -> (r: u64)
        ensures r == self.spec_number(),
    {
        self.number
    }

    /// The current volatile state of a Node.
    /// SoftState will be None if there is no update.
    /// It is not required to consume or store SoftState.
    #[inline]
    pub fn ss(&self) -> Option<&SoftState> {
        self.ss.as_ref()
    }

    /// The current state of a Node to be saved to stable storage.
    /// HardState will be None state if there is no update.
    #[inline]
    pub fn hs(&self) -> Option<&HardState> {
        self.hs.as_ref()
    }

    /// ReadStates specifies the state for read only query.
    #[inline]
    pub fn read_states(&self) -> (out: &Vec<ReadState>)
        ensures out@ == self.spec_read_states(), // [A13 F2]
    {
        &self.read_states
    }

    /// Take the ReadStates.
    #[inline]
    pub fn take_read_states(&mut self) -> (out: Vec<ReadState>)
        ensures out@ == old(self).spec_read_states(), // [A13 F2]
    {
        crate::ports::raftrs::shims::take_vec(&mut self.read_states)
    }

    /// Entries specifies entries to be saved to stable storage.
    #[inline]
    pub fn entries(&self) -> &Vec<Entry> {
        &self.entries
    }

    /// Take the Entries.
    #[inline]
    pub fn take_entries(&mut self) -> Vec<Entry> {
        crate::ports::raftrs::shims::take_vec(&mut self.entries)
    }

    /// Snapshot specifies the snapshot to be saved to stable storage.
    #[inline]
    pub fn snapshot(&self) -> &Snapshot {
        &self.snapshot
    }

    /// CommittedEntries specifies entries to be committed to a
    /// store/state-machine. These have previously been committed to stable
    /// store.
    #[inline]
    pub fn committed_entries(&self) -> &Vec<Entry> {
        self.light.committed_entries()
    }

    /// Take the CommitEntries.
    #[inline]
    pub fn take_committed_entries(&mut self) -> Vec<Entry> {
        self.light.take_committed_entries()
    }

    /// Messages specifies outbound messages to be sent.
    /// If it contains a MsgSnap message, the application MUST report back to raft
    /// when the snapshot has been received or has failed by calling ReportSnapshot.
    #[inline]
    pub fn messages(&self) -> (r: &[Message])
        ensures r@ == self.spec_messages(), // [A17b] the getter returns the certified outbox (or nothing)
    {
        if !self.is_persisted_msg {
            self.light.messages()
        } else {
            &[]
        }
    }

    /// Take the Messages.
    #[inline]
    pub fn take_messages(&mut self) -> (out: Vec<Message>)
        ensures out@ == old(self).spec_messages(), self.spec_messages().len() == 0, // [A17b]
            self.spec_persisted_messages() == old(self).spec_persisted_messages(),
    {
        if !self.is_persisted_msg {
            self.light.take_messages()
        } else {
            Vec::new()
        }
    }

    /// Persisted Messages specifies outbound messages to be sent AFTER the HardState,
    /// Entries and Snapshot are persisted to stable storage.
    #[inline]
    pub fn persisted_messages(&self) -> (r: &[Message])
        ensures r@ == self.spec_persisted_messages(), // [A17b]
    {
        if self.is_persisted_msg {
            self.light.messages()
        } else {
            &[]
        }
    }

    /// [A17b] What `messages` / `take_messages` hand out: the Ready's outbox (`spec_light_messages`, the sequence the
    /// entry theorems certify) unless it is to be sent after persisting, then nothing.
    pub closed spec fn spec_messages(&self) -> Seq<Message> {
        if !self.is_persisted_msg { self.light.messages@ } else { Seq::empty() }
    }

    /// [A17b] What `persisted_messages` hands out: the outbox when it is to be sent after persisting, else nothing.
    pub closed spec fn spec_persisted_messages(&self) -> Seq<Message> {
        if self.is_persisted_msg { self.light.messages@ } else { Seq::empty() }
    }

    /// Take the Persisted Messages.
    #[inline]
    pub fn take_persisted_messages(&mut self) -> Vec<Message> {
        if self.is_persisted_msg {
            self.light.take_messages()
        } else {
            Vec::new()
        }
    }

    /// MustSync is false if and only if
    /// 1. no HardState or only its commit is different from before
    /// 2. no Entries and Snapshot
    ///
    /// If it's false, an asynchronous write of HardState is permissible before calling
    /// [`RawNode::on_persist_ready`] or [`RawNode::advance`] or its families.
    #[inline]
    pub fn must_sync(&self) -> bool {
        self.must_sync
    }
}

/// ReadyRecord encapsulates some needed data from the corresponding Ready.
#[derive(Debug, PartialEq)] // [port, T9] `Default` hand-written below; fields `pub` (they appear in `persist_contract`)
pub struct ReadyRecord {
    pub number: u64,
    // (index, term) of the last entry from the entries in Ready
    pub last_entry: Option<(u64, u64)>,
    // (index, term) of the snapshot in Ready
    pub snapshot: Option<(u64, u64)>,
}

/// LightReady encapsulates the commit index, committed entries and
/// messages that are ready to be applied or be sent to other peers.
#[derive(Debug, PartialEq)] // [port, T9] `Default` hand-written below
pub struct LightReady {
    commit_index: Option<u64>,
    committed_entries: Vec<Entry>,
    messages: Vec<Message>,
}

impl LightReady {
    /// The current commit index.
    /// It will be None state if there is no update.
    /// It is not required to save it to stable storage.
    #[inline]
    pub fn commit_index(&self) -> Option<u64> {
        self.commit_index
    }

    /// CommittedEntries specifies entries to be committed to a
    /// store/state-machine. These have previously been committed to stable
    /// store.
    #[inline]
    pub fn committed_entries(&self) -> &Vec<Entry> {
        &self.committed_entries
    }

    /// Take the CommittedEntries.
    #[inline]
    pub fn take_committed_entries(&mut self) -> Vec<Entry> {
        crate::ports::raftrs::shims::take_vec(&mut self.committed_entries)
    }

    /// Messages specifies outbound messages to be sent.
    #[inline]
    pub fn messages(&self) -> (r: &[Message])
        ensures r@ == self.spec_messages(),
    {
        &self.messages
    }

    /// [0b-0] The outbox this LightReady carries (`advance_append` checks a non-leader's is empty).
    pub closed spec fn spec_messages(&self) -> Seq<Message> { self.messages@ }

    /// Take the Messages.
    #[inline]
    pub fn take_messages(&mut self) -> (out: Vec<Message>)
        ensures out@ == old(self).spec_messages(), self.spec_messages().len() == 0, // [A17b]
    {
        crate::ports::raftrs::shims::take_vec(&mut self.messages)
    }
}

/// RawNode is a thread-unsafe Node.
/// The methods of this struct correspond to the methods of Node and are described
/// more fully there.
pub struct RawNode<T: Storage> {
    /// The internal raft state.
    pub raft: Raft<T>,
    pub prev_ss: SoftState,
    pub prev_hs: HardState,
    // Current max number of Record and ReadyRecord.
    pub max_number: u64,
    pub records: VecDeque<ReadyRecord>,
    // Index which the given committed entries should start from.
    pub commit_since_index: u64, // [port, T9] fields `pub` (they appear in the contracts below)
    /// [A19] IOMatch's I/O record, the send half: every message handed to the host (`gen_light_ready`).
    pub sent: Tracked<crate::protocol::ghost_log_io::IoRec<Message>>, // [A24] an I/O record: extended by `hand_out` only (`scripts/io_boundary_lint.py`)
    /// [A19] and the receive half: every message handed to `step`, and where this incarnation's log began
    /// (a restarted node's log carries the receipts of its earlier life).
    pub recvd: Tracked<crate::protocol::ghost_log_io::IoRec<Message>>, // [A24] an I/O record: extended by `step` only (`scripts/io_boundary_lint.py`)
    pub recv_base: Ghost<nat>,
    /// [A26-1] IOMatch's application channel: every delivery handed to the application (`deliver_entries`,
    /// `deliver_snapshot`), and the index this incarnation's application started from.
    pub delivered: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::raftrs::surface::bindings::Delivery>>, // [A26-1] an I/O record: extended by `deliver_entries` and `deliver_snapshot` only (`scripts/io_boundary_lint.py`)
    pub deliver_base: Ghost<int>,
    /// [A26-3] IOMatch's persistence channel: everything a `Ready` or `LightReady` handed the host to persist.
    pub stored: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::raftrs::surface::bindings::Persist>>, // [A26-3] an I/O record: extended by `persist_out` only (`scripts/io_boundary_lint.py`)
    pub reported: Tracked<crate::protocol::ghost_log_io::IoRec<u64>>, // [A26-3b] an I/O record: the host's reports "persisted up to n", extended by `report_in` only (`scripts/io_boundary_lint.py`)
    pub requested: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::raftrs::surface::bindings::Request>>, // [A26-4] an I/O record: what the application handed in (proposals, reads), extended by `request_in` only (`scripts/io_boundary_lint.py`)
}

impl<T: Storage> RawNode<T> {
    /// [port, A2] Well-formedness: the node is well-formed and the applied
    /// cursor stays inside the index space.
    // [A3] The node's invariant carries the ghost-log coupling (`Raft::inv`).
    // [A10] A Ready may carry a snapshot: the apply cursor never runs past a
    // pending one (raft-rs's `ready` asserts it).
    pub open spec fn wf(&self) -> bool {
        &&& self.raft.inv()
        // [A19] IOMatch's send half: what was handed out stays recorded (`Raft::inv`'s `wire_ok` covers the queue)
        &&& crate::ports::raftrs::surface::bindings::sent_ok(self.sent@@, self.raft.universe(), self.raft.log@@)
        // [A19] IOMatch's receive half: every `Recv` this incarnation recorded reads a message handed to `step`
        &&& crate::ports::raftrs::surface::bindings::recvd_ok(self.recvd@@, self.recv_base@, self.raft.universe(), self.raft.log@@)
        // [A20-2] and the handed-out messages name this node as their sender
        &&& crate::ports::raftrs::surface::bindings::sent_from(self.sent@@, self.raft.universe(), self.raft.c@.my_id)
        // [A26-1] IOMatch's application channel: every delivery reads the replay at its `Expose(Deliver)` mark
        &&& crate::ports::raftrs::surface::bindings::delivered_ok(self.delivered@@, self.deliver_base@, self.commit_since_index as int, self.raft.universe(), self.raft.log@@)
        // [A26-3] IOMatch's persistence channel: everything handed out to persist reads the replay at its `Ready` mark
        &&& crate::ports::raftrs::surface::bindings::stored_ok(self.stored@@, self.raft.universe(), self.raft.log@@)
        // [A26-3b] every report the host made is a `Persisted` mark of the log
        &&& crate::ports::raftrs::surface::bindings::reported_ok(self.reported@@, self.raft.log@@)
        &&& self.commit_since_index < u64::MAX
        // [0b-0] the apply cursor sits between what is applied and what is committed:
        // `advance_apply` hands it to `commit_apply`, which aborts outside that range;
        // [fix F1] or, after a restart with the applied index above the commit index, at the
        // applied index (handing it back is a no-op)
        &&& self.raft.r.raft_log.applied <= self.commit_since_index
        &&& (self.commit_since_index <= self.raft.r.raft_log.committed || self.commit_since_index == self.raft.r.raft_log.applied)
        &&& self.raft.r.raft_log.unstable.snapshot is Some ==>
                self.commit_since_index <= self.raft.r.raft_log.unstable.snapshot.unwrap().spec_metadata().index
        // [B45, R2' (c)] a pending Ready record with entries has its mark: the certificate's log ends at its last entry
        &&& forall|i: int| 0 <= i < self.records@.len() && (#[trigger] self.records@[i]).last_entry is Some ==>
                crate::ports::raftrs::certs::record_marked(self.raft.log@@, self.records@[i].number,
                    self.records@[i].last_entry.unwrap().0, self.records@[i].last_entry.unwrap().1)
    }

    /// [A10 B43] The snapshot records not yet reported persisted name positions at or
    /// below the commit index and below the unstable window (what `on_persist_snap`
    /// asserts; true in every run, decided in exec by `advance_checked`).
    pub open spec fn snap_records_ok(&self) -> bool {
        forall|i: int| 0 <= i < self.records@.len() && (#[trigger] self.records@[i]).snapshot is Some ==>
            self.records@[i].snapshot.unwrap().0 <= self.raft.r.raft_log.committed
            && self.records@[i].snapshot.unwrap().0 < self.raft.r.raft_log.unstable.offset
    }

    /// [A10 B43] `snap_records_ok` decided in exec.
    pub fn snap_records_check(&self) -> (r: bool)
        requires self.wf(),
        ensures r ==> self.snap_records_ok(),
    {
        let committed = self.raft.raft_log.committed;
        let offset = self.raft.raft_log.unstable.offset;
        let mut i: usize = 0;
        while i < self.records.len()
            invariant i <= self.records@.len(), committed == self.raft.r.raft_log.committed, offset == self.raft.r.raft_log.unstable.offset,
                forall|j: int| 0 <= j < i && (#[trigger] self.records@[j]).snapshot is Some ==>
                    self.records@[j].snapshot.unwrap().0 <= committed && self.records@[j].snapshot.unwrap().0 < offset,
            decreases self.records@.len() - i,
        {
            if let Some((sidx, _)) = self.records[i].snapshot {
                if sidx > committed || sidx >= offset {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// [0b-0] `rd` is the `Ready` this node last handed out and nothing was stepped
    /// since (raft-rs's documented usage of `advance`): its number is the last
    /// record's, its hard state is the one `ready()` computed, and a non-leader's
    /// outbox is still empty (raft-rs aborts on "not leader but has new msg").
    pub open spec fn ready_matches(&self, rd: Ready) -> bool {
        &&& self.records@.len() > 0 && self.records@.last().number == rd.spec_number()
        &&& rd.spec_hs() == (if self.raft.spec_hard_state() != self.prev_hs { Some(self.raft.spec_hard_state()) } else { None::<HardState> })
        &&& self.raft.r.state != StateRole::Leader ==> self.raft.msgs@.len() == 0
    }

    /// [port, A3] The host contract of `advance`: what the last `Ready` asked to
    /// persist is now in the store. A snapshot record means the store was
    /// reset to the snapshot's index; an entries record means the store ends
    /// at the record's last index and holds the unstable window verbatim
    /// (`persisted_window_matches`). Without a snapshot record no snapshot is
    /// pending.
    /// [A3] The checkable half of `persist_contract`: the last Ready record
    /// and the log's indices agree (what `advance_checked` decides in exec).
    pub open spec fn persist_records_ok(&self) -> bool {
        &&& self.records@.len() > 0
        &&& {
            let rec = self.records@.last();
            let rl = self.raft.r.raft_log;
            // [A10] a snapshot record: the pending snapshot is the recorded one, the store
            // starts right after it and ends at it unless the record's entries went in behind
            &&& rec.snapshot is Some ==> {
                &&& rl.unstable.snapshot is Some
                &&& rl.unstable.snapshot.unwrap().spec_metadata().index == rec.snapshot.unwrap().0
                &&& rl.store.spec_first_index() == rec.snapshot.unwrap().0 + 1
                &&& rl.store.spec_last_index() >= rec.snapshot.unwrap().0
                &&& rec.last_entry is None ==> rl.store.spec_last_index() == rec.snapshot.unwrap().0
            }
            &&& rec.snapshot is None ==> rl.unstable.snapshot is None
            &&& rec.last_entry is Some ==> {
                &&& rl.unstable.entries.len() > 0
                &&& rl.unstable.offset + rl.unstable.entries.len() - 1 == rec.last_entry.unwrap().0
                &&& rl.store.spec_last_index() == rec.last_entry.unwrap().0
                &&& rl.unstable.entries@.last().term == rec.last_entry.unwrap().1 // [0b-0] `stable_entries` checks the term too
            }
        }
    }

    /// The storage half: what the host persisted reads back as the entries
    /// it was given. Not decidable here (it is a property of the storage
    /// implementation); the one clause of the contract that stays trusted.
    pub open spec fn persist_storage_ok(&self) -> bool {
        &&& self.records@.len() > 0 && self.records@.last().last_entry is Some ==>
            self.raft.r.raft_log.persisted_window_matches()
        // [A10] a snapshot record: the store applied that snapshot (its snapshot position
        // is the record's) with the prefix the Ready's snapshot carried
        &&& self.records@.len() > 0 && self.records@.last().snapshot is Some ==> {
            &&& self.raft.r.raft_log.store.spec_snapshot_index() == self.records@.last().snapshot.unwrap().0
            &&& self.raft.r.raft_log.persisted_snapshot_matches()
        }
        // [A10 B42] the hard state the host persisted is the one this node handed out, in
        // Ready order (see `RaftCore::store_hs_core_ok`)
        &&& self.raft.r.store_hs_core_ok()
    }

    pub open spec fn persist_contract(&self) -> bool {
        &&& self.persist_records_ok()
        &&& self.persist_storage_ok()
    }

    /// [A26-3b] The pending window is what the last element of `stored` handed out: its entries are the unstable
    /// entries, and a pending snapshot is its snapshot (position and term). `ready` establishes it; it is the node's
    /// half of the storage contract, about the node's state only. Opaque (`handed_window`): a host carries it from
    /// `ready` to `advance` and never looks inside.
    pub open spec fn window_as_handed(&self) -> bool {
        Self::handed_window(self.raft.r.raft_log.unstable.entries@, self.raft.r.raft_log.unstable.snapshot, self.stored@@)
    }

    #[verifier::opaque]
    pub open spec fn handed_window(win: Seq<Entry>, snap: Option<Snapshot>, d: Seq<crate::ports::raftrs::surface::bindings::Persist>) -> bool {
        &&& d.len() > 0
        &&& win == d.last().entries
        &&& snap is Some ==> {
                &&& d.last().snapshot is Some
                &&& d.last().snapshot.unwrap().spec_metadata().index == snap.unwrap().spec_metadata().index
                &&& d.last().snapshot.unwrap().spec_metadata().term == snap.unwrap().spec_metadata().term
            }
    }

    /// [A26-3b] What `ready` put on the record is what the `Ready` carries: the host reads the last element of
    /// `stored` off the `Ready` in its hands.
    pub open spec fn handed_out(&self, rd: Ready) -> bool {
        Self::handed_elem(self.stored@@, rd.spec_number(), rd.spec_entries(), rd.spec_hs(), rd.spec_snapshot())
    }

    #[verifier::opaque]
    pub open spec fn handed_elem(d: Seq<crate::ports::raftrs::surface::bindings::Persist>, number: u64, entries: Seq<Entry>, hs: Option<HardState>, snapshot: Snapshot) -> bool {
        &&& d.len() > 0
        &&& d.last().number == number
        &&& d.last().entries == entries
        &&& d.last().hs == hs
        &&& d.last().snapshot is Some ==> d.last().snapshot.unwrap() == snapshot
    }

    /// [A26-3b] Both hold of a record that just gained the element built from the window.
    proof fn lemma_handed_push(d0: Seq<crate::ports::raftrs::surface::bindings::Persist>, x: crate::ports::raftrs::surface::bindings::Persist, snap: Option<Snapshot>, snapshot: Snapshot)
        requires
            x.snapshot == (if snap is Some { Some(snapshot) } else { None::<Snapshot> }),
            snap is Some ==> snapshot.spec_metadata().index == snap.unwrap().spec_metadata().index
                && snapshot.spec_metadata().term == snap.unwrap().spec_metadata().term,
        ensures
            Self::handed_window(x.entries, snap, d0 + seq![x]),
            Self::handed_elem(d0 + seq![x], x.number, x.entries, x.hs, snapshot),
    {
        reveal(RawNode::handed_window);
        reveal(RawNode::handed_elem);
        assert((d0 + seq![x]).last() == x);
    }

    /// [A26-3b] The last certificate is the node as the last element of `stored` was handed out: its state is the
    /// replay's, its hard state the node's, and a hard state on the element is that one. `ready` establishes it; the
    /// node's half of the restart's contract. Opaque (`handed_cert`).
    pub open spec fn cert_as_handed(&self) -> bool {
        Self::handed_cert(self.raft.last_cert(), replay(self.raft.log@@), self.raft.spec_hard_state(), self.stored@@)
    }

    #[verifier::opaque]
    pub open spec fn handed_cert(k: crate::ports::raftrs::coupling::Cert, v: LState, hs: HardState, d: Seq<crate::ports::raftrs::surface::bindings::Persist>) -> bool {
        &&& k.view == v
        &&& k.durable == hs
        &&& d.len() > 0 && d.last().hs is Some ==> d.last().hs.unwrap() == hs
    }

    proof fn lemma_handed_cert(k: crate::ports::raftrs::coupling::Cert, v: LState, hs: HardState, d0: Seq<crate::ports::raftrs::surface::bindings::Persist>, x: crate::ports::raftrs::surface::bindings::Persist)
        requires k.view == v, k.durable == hs, x.hs is Some ==> x.hs.unwrap() == hs,
        ensures Self::handed_cert(k, v, hs, d0 + seq![x]),
    {
        reveal(RawNode::handed_cert);
        assert((d0 + seq![x]).last() == x);
    }

    /// [A26-3b] The restart's contract from the record. A host that has persisted the last element of `stored`
    /// (`store_holds`, the store ending where the element's entries end; no snapshot on the element) holds the
    /// log of the last certificate (`store_log_agrees`), and, when the element carries a hard state and the store
    /// has it, the certificate's hard state: the two store clauses `lemma_restart_cert_of_store` asks of the host
    /// about a certificate, from the store and what crossed. The node's half is `window_as_handed` and
    /// `cert_as_handed`, both from `ready`.
    pub proof fn lemma_restart_of_record(&self)
        requires
            self.wf(),
            self.window_as_handed(), self.cert_as_handed(),
            crate::ports::raftrs::surface::bindings::store_holds(self.raft.r.raft_log.store, self.stored@@.last()),
            self.stored@@.last().snapshot is None,
            self.stored@@.last().entries.len() > 0 ==>
                self.raft.r.raft_log.store.spec_last_index() == self.stored@@.last().entries.last().index,
        ensures
            Self::store_log_agrees(self.raft.universe(), self.raft.r.raft_log.store, self.raft.last_cert().view.log),
            self.stored@@.last().hs is Some && self.raft.r.raft_log.store.spec_hard_state() == self.stored@@.last().hs.unwrap()
                ==> self.raft.r.raft_log.store.spec_hard_state() == self.raft.last_cert().durable,
    {
        self.lemma_storage_of_record();
        reveal(RawNode::handed_window);
        reveal(RawNode::handed_cert);
        let rl = self.raft.r.raft_log;
        let u = self.raft.universe();
        let lv = self.raft.last_cert().view.log;
        assert(replay(self.raft.log@@) == self.raft.state_view());
        assert(lv == self.raft.log_view());
        assert(lv.len() == rl.spec_last_index());
        rl.store.lemma_index_facts();
        assert(rl.unstable.snapshot is None);
        if rl.unstable.entries.len() > 0 {
            assert(rl.unstable.entries@.last() == rl.unstable.entries@[rl.unstable.entries@.len() - 1]);
        }
        assert(lv.len() == rl.store.spec_last_index());
        assert forall|idx: int| rl.store.spec_first_index() <= idx <= rl.store.spec_last_index() implies
            #[trigger] lv[idx - 1] == crate::ports::raftrs::alpha::log_entry_of(u, rl.store.spec_entry_term(idx), rl.store.spec_entry_type(idx), rl.store.spec_entry_data(idx)) by {
            assert(lv[idx - 1] == rl.entry_view_at(self.raft.base(), idx));
        }
        if rl.store.spec_snapshot_index() >= 1 {
            let si = rl.store.spec_snapshot_index();
            assert(lv[si - 1] == rl.entry_view_at(self.raft.base(), si));
        }
    }

    /// [A26-3b] The storage contract from the record. The host's half is `store_holds`: the store holds what the
    /// last element of `stored` handed out (the store and what crossed, nothing of the node). The node's half is
    /// `window_as_handed`. Together they give the window and snapshot clauses of `persist_storage_ok`, which were
    /// the host's to assume about the node's unstable window. The hard-state clause (`store_hs_core_ok`) is not
    /// restated here.
    pub proof fn lemma_storage_of_record(&self)
        requires
            self.wf(),
            self.window_as_handed(),
            crate::ports::raftrs::surface::bindings::store_holds(self.raft.r.raft_log.store, self.stored@@.last()),
        ensures
            self.raft.r.raft_log.persisted_window_matches(),
            self.raft.r.raft_log.persisted_snapshot_matches(),
            self.persist_records_ok() && self.raft.r.store_hs_core_ok() ==> self.persist_storage_ok(),
    {
        reveal(RawNode::handed_window);
        let rl = self.raft.r.raft_log;
        let x = self.stored@@.last();
        assert forall|idx: int| rl.unstable.offset <= idx < rl.unstable.offset + rl.unstable.entries.len() implies
            #[trigger] rl.store.spec_entry_term(idx) == rl.unstable.entries[idx - rl.unstable.offset].term as int
            && rl.store.spec_entry_data(idx) == rl.unstable.entries[idx - rl.unstable.offset].data@
            && rl.store.spec_entry_type(idx) == rl.unstable.entries[idx - rl.unstable.offset].entry_type by {
            let i = idx - rl.unstable.offset;
            assert(rl.unstable.entries@[i] == x.entries[i]);
            assert(x.entries[i].index as int == idx);
        }
    }

    /// [A3] `persist_records_ok` decided in exec, plus the Ready being the last one taken.
    pub fn persist_records_check(&self, rd_number: u64) -> (r: bool)
        requires self.wf(),
        ensures r ==> self.persist_records_ok() && self.records@.last().number == rd_number,
    {
        if self.records.len() == 0 {
            return false;
        }
        let rec = &self.records[self.records.len() - 1];
        if rec.number != rd_number {
            return false;
        }
        let store_last = match self.raft.store().last_index() { Ok(i) => i, Err(_) => { return false; } };
        let store_first = match self.raft.store().first_index() { Ok(i) => i, Err(_) => { return false; } };
        let offset = self.raft.raft_log.unstable.offset;
        let win = self.raft.raft_log.unstable.entries.len();
        if let Some((sidx, _)) = rec.snapshot {
            // [A10] the pending snapshot is the recorded one and the store applied it
            let pending = match self.raft.raft_log.unstable_snapshot() { Some(s) => s.get_metadata().index == sidx, None => false };
            if !pending || sidx == u64::MAX || store_first != sidx + 1 || store_last < sidx {
                return false;
            }
            if rec.last_entry.is_none() && store_last != sidx {
                return false;
            }
        } else if self.raft.raft_log.unstable.snapshot.is_some() {
            return false;
        }
        if let Some((idx, t)) = rec.last_entry {
            if win == 0 {
                return false;
            }
            if offset + (win as u64) - 1 != idx || store_last != idx {
                return false;
            }
            if self.raft.raft_log.unstable.entries[win - 1].term != t { // [0b-0]
                return false;
            }
        }
        true
    }

    #[allow(clippy::new_ret_no_self)]
    /// Create a new RawNode given some [`Config`].
    // [A13 F4] Verified, and outside the gate: it promises the node's shape
    // (`Raft::wf`), not `wf()` (the gate, the coupling, the certificates), which it
    // does not establish (a `batch_append` configuration is accepted). The
    // constructors the certificate covers are `new_gated` and `new_from_store`.
    pub fn new(config: &Config, store: T, logger: &Logger) -> (r: Result<Self>)
        requires
            config.id != 0,
            store.wf(), config.max_inflight_msgs <= usize::MAX / 2, config.applied < u64::MAX,
            config.election_tick <= usize::MAX / 2,
            store.spec_first_index() - 1 == store.spec_snapshot_index(), // [A10] `Raft::new`
            store.spec_hard_state() != (HardState { term: 0, vote: 0, commit: 0 }) ==>
                store.spec_first_index() - 1 <= store.spec_hard_state().commit <= store.spec_last_index(),
            store.spec_hard_state().term < u64::MAX,
        ensures r is Ok ==> r.unwrap().raft.wf() && r.unwrap().raft.r.id == config.id && r.unwrap().records@.len() == 0,
    {
        assert_ne!(config.id, 0, "config.id must not be zero");
        let r = Raft::new(config, store, logger)?;
        let ghost recv_base0 = r.log@@.len(); // [A19] this incarnation's records start here
        let mut rn = RawNode {
            raft: r,
            prev_hs: Default::default(),
            prev_ss: Default::default(),
            max_number: 0,
            records: VecDeque::new(),
            commit_since_index: config.applied,
            sent: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recv_base: Ghost(recv_base0), // [A19]
            delivered: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-1]
            deliver_base: Ghost(config.applied as int), // [A26-1] the application starts where it applied
            stored: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3]
            reported: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3b]
            requested: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-4]
        };
        proof { crate::ports::raftrs::outputs::lemma_delivered_ok_fresh(config.applied as int, rn.raft.universe(), rn.raft.log@@); } // [A26-1]
        proof { crate::ports::raftrs::outputs::lemma_stored_ok_fresh(rn.raft.universe(), rn.raft.log@@); } // [A26-3]
        proof { crate::ports::raftrs::outputs::lemma_reported_ok_fresh(rn.raft.log@@); } // [A26-3b]
        rn.prev_hs = rn.raft.hard_state();
        rn.prev_ss = rn.raft.soft_state();
        info!(
            rn.raft.logger,
            "RawNode created with id {id}.",
            id = rn.raft.id
        );
        Ok(rn)
    }

    /// [A3] The first-submission configuration gate (audit §3.3), decided
    /// in exec so that the certificate's assumptions are checked, not trusted.
    pub open spec fn config_in_gate_spec(c: Config) -> bool {
        &&& c.id != INVALID_ID
        &&& c.read_only_option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
        &&& !c.batch_append
        &&& c.applied == 0
        &&& c.max_inflight_msgs <= usize::MAX / 2
        &&& c.election_tick <= usize::MAX / 2   // [A11-2] `Config::max_election_tick` doubles it (raft-rs's latent overflow)
    }

    pub fn config_in_gate(c: &Config) -> (r: bool)
        ensures r == Self::config_in_gate_spec(*c),
    {
        c.id != INVALID_ID
            && c.read_only_option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
            && !c.batch_append
            && c.applied == 0
            && c.max_inflight_msgs <= usize::MAX / 2
            && c.election_tick <= usize::MAX / 2 // [A11-2]
    }

    /// [A3] The constructor the certificate covers: the configuration is
    /// inside the gate, the storage is empty (first index 1, last index 0,
    /// zero hard state -- restart is not modeled), and the node starts in the
    /// spec's initial state.
    pub fn new_gated(config: &Config, store: T, logger: &Logger) -> (r: Result<Self>)
        requires store.wf(), store.synchronous(), // [0b-0] see `Storage::synchronous`
        ensures r is Ok ==> {
            let n = r.unwrap();
            &&& n.wf()
            &&& Self::config_in_gate_spec(*config)
            &&& n.raft.r.id == config.id
            &&& n.raft.r.state == StateRole::Follower
            &&& n.raft.r.term == 0
            &&& n.raft.r.vote == INVALID_ID
            &&& n.raft.r.raft_log.committed == 0
            &&& n.raft.r.raft_log.spec_last_index() == 0
            &&& n.raft.prs.votes@ == Map::<u64, bool>::empty()
            &&& n.commit_since_index == 0
            &&& n.records@.len() == 0
            // [A3] the base case of the ghost-log induction: LInit
            &&& n.raft.inv()
            &&& fully_closed(n.raft.log@@) // [A9] the configuration load is the first closed segment
            // [A20-2] a fresh node: nothing handed out or in, and no receipt in its log
            &&& n.sent@@.len() == 0 && n.recvd@@.len() == 0
            &&& n.recv_base@ == n.raft.log@@.len()
            &&& crate::ports::raftrs::surface::bindings::no_recvs(Seq::<crate::protocol::Raft::ghost_log::Entry>::empty(), n.raft.log@@)
        },
    {
        if !Self::config_in_gate(config) {
            return Err(Error::ConfigOutsideGate);
        }
        let first = match store.first_index() { Ok(i) => i, Err(_) => { return Err(Error::StoreNotEmpty); } };
        let last = match store.last_index() { Ok(i) => i, Err(_) => { return Err(Error::StoreNotEmpty); } };
        if first != 1 || last != 0 {
            return Err(Error::StoreNotEmpty);
        }
        let rs = match store.initial_state() { Ok(rs) => rs, Err(_) => { return Err(Error::StoreNotEmpty); } };
        if rs.hard_state.term != 0 || rs.hard_state.vote != 0 || rs.hard_state.commit != 0 {
            return Err(Error::StoreNotEmpty);
        }
        let mut r = match Raft::new(config, store, logger) { Ok(r) => r, Err(e) => { return Err(e); } };
        // [A3] the configuration shape the coupling relies on (`gate`): a
        // simple (non-joint) voter set, no learners, no pending auto-leave
        if !r.prs.conf.voters.outgoing_is_empty()
            || !r.prs.conf.learners.is_empty()
            || !r.prs.conf.learners_next.is_empty()
            || r.prs.conf.auto_leave
        {
            return Err(Error::ConfigOutsideGate);
        }
        // [A4] this node is one of the voters (its rank is its server index)
        if r.prs.get(r.r.id).is_none() {
            return Err(Error::ConfigOutsideGate);
        }
        // [A9] node 0 is no node (raft-rs's "no vote" / "no node" value)
        if r.prs.get(INVALID_ID).is_some() {
            return Err(Error::ConfigOutsideGate);
        }
        // [A3] bind the ghost constants to the configuration (`c_bound`);
        // [A4] servers are the voters' ranks 0..N-1
        let ghost voters = r.prs.conf.voters.incoming_view();
        // [A9] the static universe is the initial configuration; the log view ranks in it
        r.universe = Ghost(voters);
        r.r.raft_log.universe = Ghost(voters);
        r.c = Ghost(LConstants {
            servers: Set::<int>::range(0, voters.len() as int),
            init_config: idx_view(voters, voters), // [A9] the universe is the initial configuration
            my_id: rank(voters, r.r.id),
        });
        r.log = Tracked(crate::protocol::ghost_log_handle::GLog::new(r.c@)); // [A21] the fresh node's log, bound to its constants (the log was empty)
        proof { crate::protocol::ghost_log_handle::GLog::<crate::protocol::Raft::ghost_log::RaftP>::lemma_spec_of(Seq::empty(), r.c@); }
        proof {
            r.prs.conf.learners@.lemma_len0_is_empty();
            r.prs.conf.learners_next@.lemma_len0_is_empty();
            assert(r.prs.conf.learners@ =~= Set::<u64>::empty());
            assert(r.prs.conf.learners_next@ =~= Set::<u64>::empty());
            assert(r.prs.progress@.dom() =~= voters);
            assert(r.prs.conf.voters.outgoing_view() =~= Set::<u64>::empty());   // [A9-2] a stable start, no learners
            assert(r.all_voters() =~= voters);
            assert(r.prs.tracked_ids() =~= voters);
            assert(r.prs.conf_shape_ok());
            assert(r.prs.votes@.dom() =~= Set::<u64>::empty());
            assert(r.gate_base());
            assert(r.gate_role());
            assert(r.gate());
        }
        // [fix F10] (B45) no Ready handed out yet
        r.tv = crate::ports::raftrs::raft::TvTrack { term: 0, vote: 0, pending: None };
        // [A9] load the (static) configuration: the first closed segment
        r.load_config();
        proof { assert(r.inv()); }
        let ghost recv_base0 = r.log@@.len(); // [A19] this incarnation's records start here
        let mut rn = RawNode {
            raft: r,
            prev_hs: Default::default(),
            prev_ss: Default::default(),
            max_number: 0,
            records: VecDeque::new(),
            commit_since_index: config.applied,
            sent: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recv_base: Ghost(recv_base0), // [A19]
            delivered: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-1]
            deliver_base: Ghost(config.applied as int), // [A26-1] the application starts where it applied
            stored: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3]
            reported: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3b]
            requested: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-4]
        };
        proof { crate::ports::raftrs::outputs::lemma_delivered_ok_fresh(config.applied as int, rn.raft.universe(), rn.raft.log@@); } // [A26-1]
        proof { crate::ports::raftrs::outputs::lemma_stored_ok_fresh(rn.raft.universe(), rn.raft.log@@); } // [A26-3]
        proof { crate::ports::raftrs::outputs::lemma_reported_ok_fresh(rn.raft.log@@); } // [A26-3b]
        rn.prev_hs = rn.raft.hard_state();
        rn.prev_ss = rn.raft.soft_state();
        // [0b-1 probe, 2026-09-22] with `c.applied == 0` dropped from the gate, the verifier rejects
        // this constructor at exactly `commit_since_index <= committed` (port-audit §6): upstream's
        // `Raft::new` sets `applied = c.applied` past `committed` on purpose and the first `advance()`
        // then aborts in `applied_to`. The gate keeps `applied == 0`; the probe is two lines to redo.
        Ok(rn)
    }

    /// [A11] The configuration gate for a restart: `config_in_gate_spec` but for
    /// `applied`, which the host sets to its state machine's applied index.
    pub open spec fn config_in_gate_restart_spec(c: Config) -> bool {
        &&& c.id != INVALID_ID
        &&& c.read_only_option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
        &&& !c.batch_append
        &&& c.max_inflight_msgs <= usize::MAX / 2
        &&& c.applied < u64::MAX
        &&& c.election_tick <= usize::MAX / 2   // [A11-2]
    }

    pub fn config_in_gate_restart(c: &Config) -> (r: bool)
        ensures r == Self::config_in_gate_restart_spec(*c),
    {
        c.id != INVALID_ID
            && c.read_only_option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
            && !c.batch_append
            && c.max_inflight_msgs <= usize::MAX / 2
            && c.applied < u64::MAX
            && c.election_tick <= usize::MAX / 2 // [A11-2]
    }

    /// [A11] The commit index a node starts from (`Raft::new`): the stored hard
    /// state's, or the position before the store's window when nothing was ever
    /// persisted.
    pub open spec fn start_commit(store: T) -> int {
        if store.spec_hard_state() == (HardState { term: 0, vote: 0, commit: 0 }) { store.spec_first_index() - 1 } else { store.spec_hard_state().commit as int }
    }

    /// [A11] The applied index a node starts from (`Raft::new`): the configured one,
    /// or the position before the store's window.
    pub open spec fn start_applied(c: Config, store: T) -> int {
        if c.applied > 0 { c.applied as int } else { store.spec_first_index() - 1 }
    }

    /// [A11 B46] What the restart constructor decides in exec of the store: the hard
    /// state's term fits; a persisted commit index lies inside the stored log, at or
    /// after the window's start; a never-persisted hard state comes with a fresh
    /// store; the configured applied index is inside the stored log ([fix F1]: it may lie above the
    /// commit index), and is given
    /// when the store was compacted (raft-rs's `RawNode::new` would otherwise start
    /// its apply cursor below the applied index).
    pub open spec fn restart_store_ok(c: Config, store: T) -> bool {
        let hs = store.spec_hard_state();
        &&& hs.term < u64::MAX
        &&& (hs != (HardState { term: 0, vote: 0, commit: 0 }) ==> store.spec_first_index() - 1 <= hs.commit && hs.commit <= store.spec_last_index())
        &&& (hs == (HardState { term: 0, vote: 0, commit: 0 }) ==> store.spec_first_index() == 1)
        // [fix F1] B49 deleted: the applied index may lie above the commit index; the store
        // holds the applied entries (a store that lost them is outside: the spec has no state for
        // an application ahead of the log it restarts from)
        &&& c.applied as int <= store.spec_last_index()
        &&& (c.applied == 0 ==> store.spec_first_index() == 1)
    }

    /// [A11] The store holds a spec log `lv` (the one the restart certificate replays):
    /// [A14 H3] the log ends where the store does, the stored window reads as `lv` does,
    /// and the store's snapshot position carries `lv`'s term there. Nothing about the
    /// compacted positions: the store holds nothing there, and the certificate has them.
    pub open spec fn store_log_agrees(u: Set<u64>, store: T, lv: Seq<LLogEntry>) -> bool {
        &&& lv.len() == store.spec_last_index()
        &&& forall|idx: int| store.spec_first_index() <= idx <= store.spec_last_index() ==>
                #[trigger] lv[idx - 1] == crate::ports::raftrs::alpha::log_entry_of(u, store.spec_entry_term(idx), store.spec_entry_type(idx), store.spec_entry_data(idx))
        &&& store.spec_snapshot_index() >= 1 ==> lv[store.spec_snapshot_index() - 1].term == store.spec_entry_term(store.spec_snapshot_index())
    }

    /// [A11] The applied configuration floor a restarted node starts with
    /// (`conf_applied_floor`): the applied index, or the position before the window.
    pub open spec fn start_floor(c: Config, store: T) -> int {
        let a = Self::start_applied(c, store);
        let f = store.spec_first_index() - 1;
        if a >= f { a } else { f }
    }

    /// [A11 B46, B47] The ghost half of a restart. `prev` is a certificate of the
    /// previous incarnation for this cluster (the universe `u`, its constants): the one
    /// of the last Ready the host persisted -- a pending certificate at the time, or the
    /// durable one -- and its replayed state is what the store holds: the hard state
    /// (term, vote, commit), the entries (the log view), and the configuration (the
    /// `ConfState` the host stored is the one at the certificate's applied configuration
    /// index, whose entries lie at or below the configured applied index). The
    /// composition instantiates `prev` from the previous incarnation's ghost log; a
    /// host that persists Readies in order and stores the configuration it applied
    /// satisfies the rest.
    pub open spec fn restart_cert_ok(c: Config, store: T, u: Set<u64>, prev: Seq<GhostEntry>) -> bool {
        let cc = LConstants { servers: Set::<int>::range(0, u.len() as int), init_config: idx_view(u, u), my_id: rank(u, c.id) };
        let v = replay(prev);
        let hs = store.spec_hard_state();
        let cs = store.spec_conf_state();
        &&& u.contains(c.id) && !u.contains(INVALID_ID)
        &&& cs.voters@.to_set().subset_of(u) && cs.voters_outgoing@.to_set().subset_of(u)
        &&& cs.learners@.to_set().subset_of(u) && cs.learners_next@.to_set().subset_of(u)
        &&& cs_shape_ok(cs)
        &&& fully_closed(prev)
        &&& crate::protocol::Raft::ghost_log::log_inv(prev, cc)
        &&& crate::protocol::Raft::ghost_log::wf(prev)
        &&& crate::protocol::Raft::ghost_log::routed(prev)
        &&& crate::ports::raftrs::certs::certs_ok_of(cc, u, prev) // [A14 H2] its own `Ready` marks carry certificates
        &&& crate::ports::raftrs::certs::no_self_sends(prev, cc.my_id) // [B45, T1] and it sent no append or snapshot to itself
        &&& crate::ports::raftrs::certs::commits_ok(prev, cc) // [B45, R2' (e)] and its commits are witnessed
        &&& v.current_term == hs.term as int
        &&& v.has_voted == (hs.vote != 0)
        &&& v.voted_for == (if hs.vote == 0 { 0int } else { rank(u, hs.vote) })
        &&& v.commit_index == Self::start_commit(store)
        &&& Self::store_log_agrees(u, store, v.log)
        &&& v.config == idx_view(u, cs.voters@.to_set())
        &&& v.outgoing == idx_view(u, cs.voters_outgoing@.to_set())
        &&& 0 <= v.conf_index <= v.commit_index
        &&& log_conf_free(v.log, v.conf_index, Self::start_floor(c, store))
        &&& (v.conf_index == 0 ==> cs.voters@.to_set() == u && cs.voters_outgoing@.to_set() == Set::<u64>::empty())
    }

    /// [B45, M5] The certificate a restart resumes from has loaded a configuration: the stored ConfState, the whole
    /// universe when no change was applied.
    pub proof fn lemma_restart_loaded(c: Config, store: T, u: Set<u64>, prev: Seq<GhostEntry>)
        requires Self::restart_cert_ok(c, store, u, prev),
        ensures replay(prev).conf_index > 0 || replay(prev).config != Set::<int>::empty(),
    {
        let v = replay(prev);
        if v.conf_index == 0 {
            crate::ports::raftrs::coupling::lemma_idx_view_contains(u, store.spec_conf_state().voters@.to_set(), c.id);
        }
    }

    /// [A13 F3] The bridge from the host's store to `restart_cert_ok`: a certificate this
    /// node handed out (`cert_ok_of`, for the cluster `u` and this id) plus what the host
    /// must have stored and done, stated in storage terms, give the restart constructor's
    /// ghost precondition. The host's part, and nothing else (B46, B47): the store holds the
    /// certificate's hard state and log; the stored `ConfState` is the certificate's applied
    /// configuration (the initial one when no change was applied); the store passes
    /// `restart_store_ok` (checked in exec); and the applied index it restarts with does not
    /// run past a configuration entry the certificate has not applied. The certificate is
    /// the durable one at the crash (`on_persist_ready`), or its LightReady's.
    pub proof fn lemma_restart_cert_of_store(k: crate::ports::raftrs::coupling::Cert, c: Config, store: T, u: Set<u64>)
        requires
            crate::ports::raftrs::certs::cert_ok_of(k,
                LConstants { servers: Set::<int>::range(0, u.len() as int), init_config: idx_view(u, u), my_id: rank(u, c.id) }, u),
            crate::ports::raftrs::certs::certs_ok_of(
                LConstants { servers: Set::<int>::range(0, u.len() as int), init_config: idx_view(u, u), my_id: rank(u, c.id) }, u, k.log), // [A14 H2]
            crate::ports::raftrs::certs::no_self_sends(k.log, rank(u, c.id)), // [B45, T1] a prefix of a log that kept it
            crate::ports::raftrs::certs::commits_ok(k.log, // [B45, R2' (e)] likewise
                LConstants { servers: Set::<int>::range(0, u.len() as int), init_config: idx_view(u, u), my_id: rank(u, c.id) }),
            u.contains(c.id) && !u.contains(INVALID_ID),
            Self::restart_store_ok(c, store),
            // the store holds the certificate's hard state and log
            store.spec_hard_state() == k.durable,
            Self::store_log_agrees(u, store, k.view.log),
            // the stored configuration is the certificate's applied one, of nodes of the cluster
            store.spec_conf_state().voters@.to_set().subset_of(u),
            store.spec_conf_state().voters_outgoing@.to_set().subset_of(u),
            store.spec_conf_state().learners@.to_set().subset_of(u),
            store.spec_conf_state().learners_next@.to_set().subset_of(u),
            cs_shape_ok(store.spec_conf_state()),
            idx_view(u, store.spec_conf_state().voters@.to_set()) == k.view.config,
            idx_view(u, store.spec_conf_state().voters_outgoing@.to_set()) == k.view.outgoing,
            k.view.conf_index == 0 ==> store.spec_conf_state().voters@.to_set() == u
                && store.spec_conf_state().voters_outgoing@.to_set() == Set::<u64>::empty(),
            // the apply order: the applied configuration is the last one below the restart's floor
            0 <= k.view.conf_index <= k.view.commit_index,
            log_conf_free(k.view.log, k.view.conf_index, Self::start_floor(c, store)),
        ensures Self::restart_cert_ok(c, store, u, k.log),
    {
        let hs = store.spec_hard_state();
        let v = replay(k.log);
        assert(v == k.view);
        // the commit index: the persisted one, or 0 for a never-persisted hard state
        // (whose store starts at 1: `restart_store_ok`)
        if hs == (HardState { term: 0, vote: 0, commit: 0 }) {
            assert(store.spec_first_index() == 1);
            assert(Self::start_commit(store) == 0);
        }
        assert(v.commit_index == Self::start_commit(store));
    }

    /// [A11] The ghost log a restart starts with: the previous incarnation's
    /// certificate, then one step-aside segment (raft-rs's restart keeps the term,
    /// the vote, the log, the commit index and the applied configuration and forgets
    /// the role, the votes, the progress and the reads: the spec's guard-free
    /// `LStepAside`). [A14 H2] Before the segment, the restart's marks: `Ready(0)`
    /// with the certificate's hard state, covered by `Persisted(0)`, so that the
    /// durable certificate of the new incarnation is `prev` (`durable_cert`).
    pub open spec fn restart_log(prev: Seq<GhostEntry>, hs: HardState) -> Seq<GhostEntry> {
        crate::ports::raftrs::certs::restart_log(prev, hs) // [B45, M5] stated where the composition reads it
    }

    /// [A11] The restart constructor the certificate covers: `new_gated`'s twin for a
    /// store the host persisted. The configuration is inside the gate but for
    /// `applied`; the store is checked in exec (`restart_store_ok`: a store the node
    /// cannot have persisted is refused with `StoreInvalid`); the ghost argument
    /// `prev` is the certificate the node resumes from (`restart_cert_ok`, the caller's:
    /// B46, B47). The new incarnation's ghost log is `prev` followed by a step-aside
    /// (`restart_log`), and `prev` is its durable certificate: a crash before its first
    /// Ready is persisted resumes from `prev` again.
    #[verifier::spinoff_prover] // [B45, R2' (c)] the records-and-marks clause of `wf` tipped it over its limit
    #[verifier::rlimit(40)] // [A21] the log is read through its handle
    pub fn new_from_store(config: &Config, store: T, logger: &Logger, Ghost(u): Ghost<Set<u64>>, Ghost(prev): Ghost<Seq<GhostEntry>>) -> (r: Result<Self>)
        requires store.wf(), store.synchronous(), // [0b-0] see `Storage::synchronous`
            store.spec_first_index() - 1 == store.spec_snapshot_index(), // [A10] `Raft::new`
            Self::restart_cert_ok(*config, store, u, prev),
        ensures r is Ok ==> {
            let n = r.unwrap();
            &&& n.wf()
            &&& Self::config_in_gate_restart_spec(*config)
            &&& Self::restart_store_ok(*config, store)
            &&& n.raft.r.id == config.id
            &&& n.raft.r.state == StateRole::Follower
            &&& n.raft.universe@ == u
            &&& crate::ports::raftrs::certs::durable_cert(n.raft.log@@).log == prev
            &&& n.raft.log@@ == Self::restart_log(prev, store.spec_hard_state())
            &&& fully_closed(n.raft.log@@)
            &&& n.records@.len() == 0
        },
    {
        if !Self::config_in_gate_restart(config) {
            return Err(Error::ConfigOutsideGate);
        }
        let first = match store.first_index() { Ok(i) => i, Err(_) => { return Err(Error::StoreInvalid); } };
        let last = match store.last_index() { Ok(i) => i, Err(_) => { return Err(Error::StoreInvalid); } };
        let rs = match store.initial_state() { Ok(rs) => rs, Err(_) => { return Err(Error::StoreInvalid); } };
        let hs = rs.hard_state;
        let fresh = hs.term == 0 && hs.vote == 0 && hs.commit == 0;
        if hs.term == u64::MAX {
            return Err(Error::StoreInvalid);
        }
        if !fresh && (hs.commit < first - 1 || hs.commit > last) {
            return Err(Error::StoreInvalid);
        }
        if fresh && first != 1 {
            return Err(Error::StoreInvalid);
        }
        if config.applied > last { // [fix F1] (B49 deleted: was `config.applied > start_commit`)
            return Err(Error::StoreInvalid);
        }
        if config.applied == 0 && first != 1 {
            return Err(Error::StoreInvalid);
        }
        proof { assert(Self::restart_store_ok(*config, store)); }
        let mut r = match Raft::new(config, store, logger) { Ok(r) => r, Err(e) => { return Err(e); } };
        // [A11] bind the ghost constants to the cluster (`c_bound`) and the log to the
        // certificate (the spec fields raft-rs does not keep are read from its replay)
        let ghost v = replay(prev);
        let ghost cs = store.spec_conf_state();
        r.universe = Ghost(u);
        r.r.raft_log.universe = Ghost(u);
        r.c = Ghost(LConstants {
            servers: Set::<int>::range(0, u.len() as int),
            init_config: idx_view(u, u),
            my_id: rank(u, r.r.id),
        });
        proof { crate::protocol::Raft::ghost_log::lemma_fully_closed_props(prev); }
        r.log = Tracked(crate::protocol::ghost_log_handle::GLog::from_log(prev, r.c@)); // [A21] the restarted node's log: the certificate's
        proof { crate::protocol::ghost_log_handle::GLog::<crate::protocol::Raft::ghost_log::RaftP>::lemma_spec_of(prev, r.c@); }
        proof {
            // the log view over the certificate's log is that log: the store holds the window
            // and the snapshot's term, the certificate the rest (an empty unstable window)
            assert(r.r.raft_log.unstable.offset == store.spec_last_index() + 1);
            let lv = replay(prev).log;
            assert(r.base() == lv);
            assert forall|k: int| 0 <= k < r.r.raft_log.spec_last_index() implies
                #[trigger] r.log_view()[k] == lv[k] by {
                let idx = k + 1;
                assert(idx < r.r.raft_log.unstable.offset);
                if idx <= r.r.raft_log.compacted_floor() {
                    if idx == store.spec_snapshot_index() {
                        assert(lv[k].term == store.spec_entry_term(idx));
                    }
                } else {
                    assert(store.spec_first_index() <= idx <= store.spec_last_index());
                }
            }
            assert(r.log_view() =~= lv);
            assert(r.reads_view() =~= Seq::<LReadReq>::empty());
            assert(r.prs.progress@.dom() == r.prs.tracked_ids());
            assert(r.all_voters() =~= cs.voters@.to_set().union(cs.voters_outgoing@.to_set()));
            assert(r.gate_base());
            assert(r.gate_role());
            assert(r.gate());
            assert(r.c_bound());
            assert(r.wire_ok());
            assert(r.wf());
            assert(crate::ports::raftrs::certs::certs_ok_of(r.c@, r.universe(), r.log@@));
        }
        // [A14 H2] the restart's marks: the previous certificate, covered
        let ghost lp = r.log@@;
        proof { r.log.borrow_mut().mark(crate::protocol::ghost_log_core::mark_of(crate::ports::raftrs::certs::ready_mark_of(hs, 0))); } // [A21]
        proof {
            crate::protocol::Raft::ghost_log::lemma_push_mark(lp, crate::protocol::ghost_log_core::mark_of(crate::ports::raftrs::certs::ready_mark_of(hs, 0)), r.c@);
            lemma_routed_push_non_close(lp, crate::ports::raftrs::certs::ready_mark_of(hs, 0));
            assert(r.wire_ok());
            Self::lemma_restart_loaded(*config, store, u, prev); // [B45, M5] the restored configuration is loaded
            assert(crate::ports::raftrs::certs::cert_ok_of(Cert { log: lp, view: replay(lp), durable: hs, number: 0 }, r.c@, u));
            crate::ports::raftrs::certs::lemma_certs_push_ready(r.c@, u, lp, hs, 0);
        }
        let ghost lq = r.log@@;
        proof { r.log.borrow_mut().mark(crate::protocol::ghost_log_core::mark_of(crate::ports::raftrs::certs::persisted_mark_of(0))); } // [A21]
        // [fix F10] (B45) the stored term and vote, nothing pending
        r.tv = crate::ports::raftrs::raft::TvTrack { term: hs.term, vote: hs.vote, pending: None };
        proof {
            crate::protocol::Raft::ghost_log::lemma_push_mark(lq, crate::protocol::ghost_log_core::mark_of(crate::ports::raftrs::certs::persisted_mark_of(0)), r.c@);
            lemma_routed_push_non_close(lq, crate::ports::raftrs::certs::persisted_mark_of(0));
            assert(r.wire_ok());
            crate::ports::raftrs::certs::lemma_b45_restart(prev, hs, r.c@.my_id);
            assert(r.certs_ok());
        }
        // [A11] the restart segment: one step-aside
        let ghost l0 = r.log@@;
        proof { r.log.borrow_mut().open(GhostEntry::Tick); } // [A21]
        proof {
            crate::ports::raftrs::certs::lemma_b45_push_auto(l0, GhostEntry::Tick, r.c@.my_id, r.tv.term, r.tv.vote, r.tv.pending); // [fix F10] (B45)
            lemma_seg_open(l0, GhostEntry::Tick, r.c@);
            lemma_routed_push_non_close(l0, GhostEntry::Tick);
            assert(r.wire_ok());
        }
        // [experiment] the permission before anything is recorded: the restart's StepAside, its four writes, no message
        let ghost x1 = LogValue::VRole(LServerRole::Follower);
        let ghost x2 = LogValue::VIntSet(Set::<int>::empty());
        let ghost x3 = LogValue::VReads(Seq::<LReadReq>::empty());
        let ghost x4 = LogValue::VIntSet(Set::<int>::empty());
        let ghost sperm = crate::ports::raftrs::coupling::RPerm { label: ActionLabel::StepAside, sends: Seq::<crate::protocol::Raft::types::LRaftMessage>::empty(),
            post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..v } };
        proof {
            use crate::ports::raftrs::coupling::{app, wr, no_sets, lemma_pre, lemma_no_sets};
            let t1 = app(v, true, LogField::Role, x1);
            let t2 = app(t1, true, LogField::VotesGranted, x2);
            let t3 = app(t2, true, LogField::PendingReads, x3);
            let w4 = wr(true, LogField::ServedCtxs, x4, no_sets());
            let w3 = wr(true, LogField::PendingReads, x3, w4);
            let w2 = wr(true, LogField::VotesGranted, x2, w3);
            lemma_pre(sperm, t3, true, LogField::ServedCtxs, x4, no_sets());
            lemma_pre(sperm, t2, true, LogField::PendingReads, x3, w4);
            lemma_pre(sperm, t1, true, LogField::VotesGranted, x2, w3);
            lemma_pre(sperm, v, true, LogField::Role, x1, w2);
            lemma_no_sets(sperm.post);
            assert(app(t3, true, LogField::ServedCtxs, x4) == sperm.post);
            assert(seg_state(r.log@@) == v);
            assert(replay(r.log@@) == v);
            assert(LStepAside(v, sperm.post, r.c@, sperm.sends));
            assert(seg_sends(r.log@@) =~= Seq::<crate::protocol::Raft::types::LRaftMessage>::empty());
            assert(sperm.sends.take(0) =~= sperm.sends);
            r.log.borrow_mut().certify_with(sperm, wr(true, LogField::Role, x1, w2));
        }
        r.ghost_set(Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Follower)));
        r.ghost_set(Ghost(LogField::VotesGranted), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        r.ghost_set(Ghost(LogField::PendingReads), Ghost(LogValue::VReads(Seq::<LReadReq>::empty())));
        r.ghost_set(Ghost(LogField::ServedCtxs), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        proof {
            assert(replay(r.log@@) == (LState {
                role: LServerRole::Follower,
                votes_granted: Set::<int>::empty(),
                pending_reads: Seq::<LReadReq>::empty(),
                served_ctxs: Set::<int>::empty(),
                ..v
            }));
            assert(r.state_view() == replay(r.log@@));
            assert(r.coupled());
            assert(seg_state(r.log@@) == v);
            assert(seg_sends(r.log@@) == Seq::<crate::protocol::Raft::types::LRaftMessage>::empty());
            assert(seg_dsts_ok(r.log@@, ActionLabel::StepAside)) by {
                lemma_no_send_entries(r.log@@, last_boundary(r.log@@), r.log@@.len() as int);
            }
        }
        r.close_seg_done(Ghost(sperm));   // [SR] certified before the first record
        proof {
            assert(r.log@@ == Self::restart_log(prev, hs));
            assert(r.role_inv()); // [A14 H1] on the restart segment's replay: the tally and the answered contexts are reset
            assert(r.certs_ok());
            // [A14 H2] the durable certificate is the previous one
            assert forall|k: int| prev.len() + 2 <= k < r.log@@.len() implies !crate::ports::raftrs::certs::is_ready_mark(#[trigger] r.log@@[k]) by {}
            assert(r.log@@.take(prev.len() as int) =~= prev);
            crate::ports::raftrs::certs::lemma_durable_pos_restart(prev, hs, r.log@@);
            assert(r.r.read_states@ =~= Seq::<crate::ports::raftrs::read_only::ReadState>::empty()); // [A13 F2]
            crate::ports::raftrs::outputs::lemma_read_outs_empty(r.log@@);
            assert(r.inv());
        }
        let ghost recv_base0 = r.log@@.len(); // [A19] this incarnation's records start here
        let mut rn = RawNode {
            raft: r,
            prev_hs: Default::default(),
            prev_ss: Default::default(),
            max_number: 0,
            records: VecDeque::new(),
            commit_since_index: config.applied,
            sent: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A19, A24]
            recv_base: Ghost(recv_base0), // [A19]
            delivered: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-1]
            deliver_base: Ghost(config.applied as int), // [A26-1] the application starts where it applied
            stored: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3]
            reported: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-3b]
            requested: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [A26-4]
        };
        proof { crate::ports::raftrs::outputs::lemma_delivered_ok_fresh(config.applied as int, rn.raft.universe(), rn.raft.log@@); } // [A26-1]
        proof { crate::ports::raftrs::outputs::lemma_stored_ok_fresh(rn.raft.universe(), rn.raft.log@@); } // [A26-3]
        proof { crate::ports::raftrs::outputs::lemma_reported_ok_fresh(rn.raft.log@@); } // [A26-3b]
        rn.prev_hs = rn.raft.hard_state();
        rn.prev_ss = rn.raft.soft_state();
        proof { assert(rn.wf()); }
        Ok(rn)
    }

    /// [A3] The message types the first-submission gate keeps off the wire.
    pub fn gated_msg_type(t: MessageType) -> (r: bool)
        ensures r == crate::ports::raftrs::raft::gated_msg_type_spec(t),
    {
        false // [A10] no type is gated any more

    }

    step_contract! {
    /// [A3] `step` behind the network-boundary validator: gated message
    /// types and messages that fail `step_pre` are refused (the spec treats a
    /// refused message as lost), everything else is stepped. The certificate
    /// covers hosts that deliver through this entry point.
    pub fn step_checked(&mut self, m: Message) -> Result<()>
        requires
            // [A9 B34] a configuration proposal names a node of the initial
            // configuration (the universe is ghost: the caller's contract)
            old(self).raft.propose_in_universe(m),
            // [A10 B40] a snapshot's ghost half is the caller's
            (m.msg_type == MessageType::MsgSnapshot && m.snapshot is Some)
                ==> crate::ports::raftrs::coupling::snapshot_ok_ghost(old(self).raft.universe(), old(self).raft.c@, m.snapshot.unwrap()),
        ensures crate::ports::raftrs::surface::bindings::recv_step(old(self).recvd@@, self.recvd@@, self.raft.universe(), old(self).raft.log@@, self.raft.log@@), // [8.6] against the log: every `Recv` written here reads the message handed in
            crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@) || crate::protocol::ghost_log_io::recvd_gains(old(self).recvd@@, self.recvd@@, seq![m]), // [A24] IOMatch at the step: what crossed
    {
        if Self::gated_msg_type(m.get_msg_type()) {
            return Err(Error::StepOutsideGate);
        }
        if !self.raft.valid_incoming(&m) {
            return Err(Error::StepInvalid);
        }
        self.step(m)
    }
    } // step_contract!

    step_contract! {
    /// [A3] `advance` behind the persistence check: the Ready being advanced
    /// must be the last one taken and the log's indices must agree with its
    /// record (`persist_records_ok`). The storage half of the contract --
    /// what was persisted reads back as given -- stays a precondition: it is
    /// a property of the storage implementation, the certificate's one
    /// trusted component.
    pub fn advance_checked(&mut self, rd: Ready) -> (r: Result<LightReady>)
        requires
            // [A9-2] the automatic leave a leader proposes on applying the joint entry needs room
            old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(),
            old(self).persist_storage_ok(),
            old(self).ready_matches(rd), // [0b-0]
            old(self).raft.apply_ok(old(self).commit_since_index as int), // [A9] `advance` applies up to the last Ready's committed entries
        ensures crate::ports::raftrs::surface::bindings::sent_step(old(self).sent@@, self.sent@@, self.raft.universe(), self.raft.log@@), // [8.6] against the log: what was handed out here is recorded
            r is Ok ==> crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, r->Ok_0.spec_messages()), r is Err ==> crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            r is Ok ==> self.light_certified(r->Ok_0), // [A13 F3]
    {
        if !self.persist_records_check(rd.number()) {
            return Err(Error::PersistContractViolated);
        }
        if !self.snap_records_check() { // [A10 B43]
            return Err(Error::PersistContractViolated);
        }
        Ok(self.advance(rd))
    }
    } // step_contract!

    /// Create a new RawNode given some [`Config`] and the default logger.
    ///
    /// The default logger is an `slog` to `log` adapter.
    #[cfg(feature = "default-logger")]
    #[allow(clippy::new_ret_no_self)]
    #[verifier::external_body]
    pub fn with_default_logger(c: &Config, store: T) -> Result<Self> {
        Self::new(c, store, &crate::ports::raftrs::default_logger())
    }

    step_contract! {
    /// Sets priority of node.
    #[inline]
    pub fn set_priority(&mut self, priority: i64)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        let ghost pre = self.raft;
        self.raft.set_priority(priority);
        proof {
            assert(self.raft.state_view() == pre.state_view());
            assert(self.raft.match_view() =~= pre.match_view());
            assert(self.raft.votes_view() =~= pre.votes_view());
            assert(self.raft.inv());
        }
    }
    } // step_contract!

    step_contract! {
    /// Tick advances the internal logical clock by a single tick.
    ///
    /// Returns true to indicate that there will probably be some readiness which
    /// needs to be handled.
    pub fn tick(&mut self) -> bool
        requires old(self).raft.headroom(), old(self).raft.singleton_persisted(), // [0b-0 B23]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.raft.tick()
    }
    } // step_contract!

    step_contract! {
    /// Campaign causes this RawNode to transition to candidate state.
    pub fn campaign(&mut self) -> Result<()>
        requires old(self).raft.headroom(),   // [fix F7] no `promotable`
            old(self).raft.singleton_persisted(), // [0b-0 B23]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgHup);
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        self.raft.step(m)
    }
    } // step_contract!

    step_contract! {
    /// Propose proposes data to be appended to the raft log.
    pub fn propose(&mut self, context: impl Into<Bytes>, data: impl Into<Bytes>) -> Result<()>
        requires old(self).raft.index_headroom(),
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.requested@@.len() == old(self).requested@@.len() + 1 && self.requested@@.last() is Propose, // [A26-4] the proposal is on the record
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgPropose);
        m.from = self.raft.id;
        let mut e = Entry::default();
        e.data = data.into();
        e.context = context.into();
        let ghost rq0 = self.requested@@;
        self.request_in(Ghost(crate::ports::raftrs::surface::bindings::Request::Propose { data: e.data@ })); // [A26-4] the payload crosses
        proof { crate::protocol::ghost_log_exec::lemma_grows_concat(rq0, seq![crate::ports::raftrs::surface::bindings::Request::Propose { data: e.data@ }]); }
        m.set_entries(vec![e]); // [port, T2] `.into()`: already a Vec<Entry>
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        self.raft.step(m)
    }
    } // step_contract!

    step_contract! {
    /// Broadcast heartbeats to all the followers.
    ///
    /// If it's not leader, nothing will happen.
    pub fn ping(&mut self)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.raft.ping()
    }
    } // step_contract!

}

} // verus!

impl<T: Storage> RawNode<T> {
    /// ProposeConfChange proposes a config change.
    ///
    /// If the node enters joint state with `auto_leave` set to true, it's
    /// caller's responsibility to propose an empty conf change again to force
    /// leaving joint state.
    pub fn propose_conf_change(
        &mut self,
        context: impl Into<Bytes>,
        cc: impl ConfChangeI,
    ) -> Result<()> {
        let (data, ty) = if let Some(cc) = cc.as_v1() {
            (cc.write_to_bytes()?, EntryType::EntryConfChange)
        } else {
            (cc.as_v2().write_to_bytes()?, EntryType::EntryConfChangeV2)
        };
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgPropose);
        let mut e = Entry::default();
        e.set_entry_type(ty);
        e.data = data.into();
        e.context = context.into();
        m.set_entries(vec![e]); // [port, T2] `.into()`: already a Vec<Entry>
        self.raft.step(m)
    }
}

verus! {

impl<T: Storage> RawNode<T> {


}

} // verus!

impl<T: Storage> RawNode<T> {
    /// Applies a config change to the local node. The app must call this when it
    /// applies a configuration change, except when it decides to reject the
    /// configuration change, in which case no call must take place.
    pub fn apply_conf_change(&mut self, cc: &impl ConfChangeI) -> Result<ConfState> {
        self.raft.apply_conf_change(&cc.as_v2())
    }
}

verus! {

impl<T: Storage> RawNode<T> {


    step_contract! {
    /// Step advances the state machine using the given message.
    pub fn step(&mut self, m: Message) -> Result<()>
        requires old(self).raft.step_pre(m),
            old(self).raft.propose_in_universe(m), // [A9 B34]
        ensures crate::ports::raftrs::surface::bindings::recv_step(old(self).recvd@@, self.recvd@@, self.raft.universe(), old(self).raft.log@@, self.raft.log@@), // [8.6] against the log: every `Recv` written here reads the message handed in
            crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_gains(old(self).recvd@@, self.recvd@@, seq![m]), // [A24] IOMatch at the step: what crossed
            self.recvd@@ == old(self).recvd@@.push(m), // [A19] the message joins the I/O record
    {
        proof { self.recvd.borrow_mut().cross(seq![m]); crate::protocol::ghost_log_io::lemma_crossed_one(old(self).recvd@@, self.recvd@@, m); } // [A19, A24] the receive wrapper: the message handed in joins the record
        // Ignore unexpected local messages receiving over network
        if is_local_msg(m.get_msg_type()) {
            return Err(Error::StepLocalMsg);
        }
        if self.raft.prs().get(m.from).is_some() || !is_response_msg(m.get_msg_type()) {
            return self.raft.step(m);
        }
        Err(Error::StepPeerNotFound)
    }
    } // step_contract!

    step_contract! {
    /// A callback when entries are fetched asynchronously.
    /// The context should provide the context passed from Storage.entries().
    /// See more in the comment of Storage.entries().
    ///
    /// # Panics
    ///
    /// Panics if passed with the context of context.can_async() == false
    // [A3] asynchronous entry fetching is outside the gate (the store never
    // defers a read inside it)
    pub fn on_entries_fetched(&mut self, context: GetEntriesContext)
        requires outside_gate(),
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        match context.0 {
            GetEntriesFor::SendAppend {
                to,
                term,
                aggressively,
            } => {
                if self.raft.term != term || self.raft.state != StateRole::Leader {
                    // term or leadership has changed
                    return;
                }
                if self.raft.prs().get(to).is_none() {
                    // the peer has been removed, do nothing
                    return;
                }

                if aggressively {
                    self.raft.send_append_aggressively(to)
                } else {
                    self.raft.send_append(to)
                }
            }
            GetEntriesFor::Empty(can_async) if can_async => {}
            _ => panic!("shouldn't call callback on non-async context"),
        }
    }
    } // step_contract!

    /// [port, SR] The send interface: the one place where messages leave the node. Everything the handlers queued
    /// (`RaftCore::send` pushes into `raft.msgs`, which the host never sees) is taken out here for the `Ready`, and
    /// joins the I/O record `sent`. It requires IOMatch of the queue (`wire_ok`): every modeled message in it is
    /// recorded in the log, component by component. A `Send` is recorded only in a certified segment
    /// (`ghost_send_perm`, or the leader's emission, shown legal before it is written), so what leaves is certified,
    /// then recorded, then handed out: the leader's appends and heartbeats included.
    fn hand_out(&mut self) -> (out: Vec<Message>)
        requires old(self).raft.wire_ok(),
        ensures
            out@ == old(self).raft.msgs@,
            self.raft.msgs@.len() == 0,
            crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, out@), // [A24] the send wrapper's contract: the record gains exactly what leaves
            self.raft == (Raft { msgs: self.raft.msgs, ..old(self).raft }),
            *self == (RawNode { raft: self.raft, sent: self.sent, ..*old(self) }),
    {
        let out = crate::ports::raftrs::shims::take_vec(&mut self.raft.msgs);
        proof { self.sent.borrow_mut().cross(out@); } // [A24]
        out
    }

    /// [A26-3] The persistence interface: what the host is told to persist crosses here, at the `Ready` mark just
    /// recorded (`Expose(Persist)`), at which it reads the replay (`persist_reads`). It joins the I/O record `stored`.
    fn persist_out(&mut self, Ghost(x): Ghost<crate::ports::raftrs::surface::bindings::Persist>)
        requires
            crate::ports::raftrs::surface::bindings::stored_ok(old(self).stored@@, old(self).raft.universe(), old(self).raft.log@@),
            old(self).raft.log@@.len() > 0,
            crate::ports::raftrs::surface::bindings::persist_at(old(self).raft.universe(), x, old(self).raft.log@@, old(self).raft.log@@.len() - 1),
        ensures
            crate::protocol::ghost_log_io::crossed(old(self).stored@@, self.stored@@, seq![x]),
            crate::ports::raftrs::surface::bindings::stored_ok(self.stored@@, self.raft.universe(), self.raft.log@@),
            *self == (RawNode { stored: self.stored, ..*old(self) }),
    {
        let ghost d0 = self.stored@@;
        proof {
            self.stored.borrow_mut().cross(seq![x]); // [A26-3]
            crate::ports::raftrs::outputs::lemma_stored_ok_cross(d0, self.raft.universe(), self.raft.log@@, x, self.raft.log@@.len() - 1);
            assert(self.stored@@ == d0.push(x));
        }
    }

    /// [A26-4] The application's request interface: a proposal's payload or a read's context crosses here and joins
    /// the I/O record `requested`. Nothing else of the node moves.
    fn request_in(&mut self, Ghost(x): Ghost<crate::ports::raftrs::surface::bindings::Request>)
        ensures
            crate::protocol::ghost_log_io::crossed(old(self).requested@@, self.requested@@, seq![x]),
            *self == (RawNode { requested: self.requested, ..*old(self) }),
    {
        proof { self.requested.borrow_mut().cross(seq![x]); } // [A26-4]
    }

    /// [A26-3b] The host's report interface: "persisted up to `n`" crosses here, at the `Persisted` mark just
    /// recorded with that number (`Confirm(Persisted)`). It joins the I/O record `reported`.
    fn report_in(&mut self, n: u64)
        requires
            crate::ports::raftrs::surface::bindings::reported_ok(old(self).reported@@, old(self).raft.log@@),
            old(self).raft.log@@.len() > 0,
            old(self).raft.log@@.last() == crate::ports::raftrs::certs::persisted_mark_of(n),
        ensures
            crate::protocol::ghost_log_io::crossed(old(self).reported@@, self.reported@@, seq![n]),
            crate::ports::raftrs::surface::bindings::reported_ok(self.reported@@, self.raft.log@@),
            *self == (RawNode { reported: self.reported, ..*old(self) }),
    {
        let ghost d0 = self.reported@@;
        proof {
            self.reported.borrow_mut().cross(seq![n]); // [A26-3b]
            assert(crate::ports::raftrs::surface::bindings::report_at(n, self.raft.log@@, self.raft.log@@.len() - 1));
            crate::ports::raftrs::outputs::lemma_reported_ok_cross(d0, self.raft.log@@, n, self.raft.log@@.len() - 1);
            assert(self.reported@@ == d0.push(n));
        }
    }

    /// [A26-3] What a `Ready` hands out to persist reads the replay: the unstable entries are the log's tail, the
    /// hard state is the state's, a pending snapshot is the committed prefix up to its index.
    proof fn lemma_ready_persist_reads(pre: Raft<T>, x: crate::ports::raftrs::surface::bindings::Persist)
        requires
            pre.inv(),
            x.entries == pre.r.raft_log.unstable.entries@,
            x.hs is Some ==> x.hs.unwrap() == pre.spec_hard_state(),
            x.snapshot is Some ==> pre.r.raft_log.unstable.snapshot is Some
                && x.snapshot.unwrap().prefix == pre.r.raft_log.unstable.snapshot.unwrap().prefix
                && x.snapshot.unwrap().spec_metadata().index == pre.r.raft_log.unstable.snapshot.unwrap().spec_metadata().index,
            x.commit is None,
        ensures
            crate::ports::raftrs::surface::bindings::persist_reads(pre.universe(), x, replay(pre.log@@)),
    {
        let rl = pre.r.raft_log;
        let u = pre.universe();
        let s = replay(pre.log@@);
        assert(s == pre.state_view());
        assert(s.log == pre.log_view());
        assert(pre.log_view().len() == rl.spec_last_index());
        let es = x.entries;
        assert forall|i: int| 0 <= i < es.len() implies {
            &&& 1 <= (#[trigger] es[i]).index && es[i].index as int <= s.log.len()
            &&& es[i].index as int == es[0].index + i
            &&& crate::ports::raftrs::surface::views::entry_view(u, es[i]) == s.log[es[i].index - 1]
        } by {
            let idx = rl.unstable.offset + i;
            assert(es[i].index as int == idx);
            assert(es[0].index as int == rl.unstable.offset);
            rl.store.lemma_index_facts();
            rl.lemma_view_entry(pre.base(), idx);
        }
        if es.len() > 0 {
            assert(es.last() == es[es.len() - 1]);
        }
        if x.snapshot is Some {
            let sn = x.snapshot.unwrap();
            let n = sn.spec_metadata().index as int;
            assert forall|k: int| 0 <= k < n implies #[trigger] pre.log_view()[k] == sn.prefix@[k] by {
                assert(pre.log_view()[k] == rl.entry_view_at(pre.base(), k + 1));
            }
            assert(pre.log_view().take(n) =~= sn.prefix@);
        }
    }

    /// [A26-1] The application interface: what the application is handed crosses here. The delivery's
    /// `Expose(Deliver)` mark is recorded in the log, at which it reads the replay (`delivery_reads`), and the
    /// delivery joins the I/O record `delivered`. Called where raft-rs moves its delivery cursor
    /// (`commit_since_index`): committed entries in `gen_light_ready`, a snapshot in `ready`.
    fn deliver(&mut self, Ghost(x): Ghost<crate::ports::raftrs::surface::bindings::Delivery>, Ghost(prev): Ghost<int>)
        requires
            old(self).raft.inv(),
            crate::ports::raftrs::surface::bindings::delivered_ok(old(self).delivered@@, old(self).deliver_base@, prev, old(self).raft.universe(), old(self).raft.log@@),
            crate::ports::raftrs::surface::bindings::delivery_follows(x, prev),
            crate::ports::raftrs::surface::bindings::delivery_reads(old(self).raft.universe(), x, replay(old(self).raft.log@@)),
            crate::ports::raftrs::surface::bindings::delivery_to(x) < u64::MAX,
        ensures
            self.raft.inv(),
            self.raft.log@@ == old(self).raft.log@@.push(crate::ports::raftrs::surface::bindings::deliver_mark_of(crate::ports::raftrs::surface::bindings::delivery_to(x) as u64)),
            crate::protocol::Raft::ghost_log::log_grows(old(self).raft.log@@, self.raft.log@@),
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).raft.log@@, self.raft.log@@),
            crate::ports::raftrs::certs::marks_kept(old(self).raft.log@@, self.raft.log@@),
            replay(self.raft.log@@) == replay(old(self).raft.log@@),
            old(self).raft.has_ready() ==> self.raft.has_ready() && self.raft.last_cert() == old(self).raft.last_cert(),
            self.raft == (Raft { log: self.raft.log, ..old(self).raft }),
            crate::protocol::ghost_log_io::crossed(old(self).delivered@@, self.delivered@@, seq![x]),
            crate::ports::raftrs::surface::bindings::delivered_ok(self.delivered@@, self.deliver_base@, crate::ports::raftrs::surface::bindings::delivery_to(x), self.raft.universe(), self.raft.log@@),
            *self == (RawNode { raft: self.raft, delivered: self.delivered, ..*old(self) }),
    {
        let ghost l0 = self.raft.log@@;
        let ghost d0 = self.delivered@@;
        let ghost to = crate::ports::raftrs::surface::bindings::delivery_to(x);
        proof {
            // the delivery brings the application to a committed index (`delivery_reads` at its last entry)
            match x {
                crate::ports::raftrs::surface::bindings::Delivery::Entries(es) => { assert(es[es.len() - 1] == es.last()); }
                crate::ports::raftrs::surface::bindings::Delivery::Snapshot(sn) => {}
            }
            assert(to >= 0);
        }
        self.raft.ghost_mark_deliver(Ghost(to as u64));
        proof {
            self.delivered.borrow_mut().cross(seq![x]); // [A26-1]
            crate::ports::raftrs::outputs::lemma_delivered_ok_push(d0, self.deliver_base@, prev, self.raft.universe(), l0, x);
            assert(self.delivered@@ == d0.push(x));
        }
    }

    step_contract! {
    /// Generates a LightReady that has the committed entries and messages but no commit index.
    fn gen_light_ready(&mut self) -> (rd: LightReady)
        ensures crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, rd.spec_messages()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.raft.prs.conf == old(self).raft.prs.conf, self.records == old(self).records,
            self.max_number == old(self).max_number, // [B45, R2' (c)] the Ready being built keeps its number
            // [0b-0] only the uncommitted-size bookkeeping, the outbox and the apply cursor move
            self.raft.r == (RaftCore { uncommitted_state: self.raft.r.uncommitted_state, ..old(self).raft.r }),
            self.raft.conf_g() == old(self).raft.conf_g(), // [A9]
            // [A11] the log grows by at most the delivery's `Expose(Deliver)` mark [A26-1]: same replay, same certificates
            crate::ports::raftrs::certs::marks_kept(old(self).raft.log@@, self.raft.log@@),
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).raft.log@@, self.raft.log@@),
            replay(self.raft.log@@) == replay(old(self).raft.log@@),
            old(self).raft.has_ready() ==> self.raft.has_ready() && self.raft.last_cert() == old(self).raft.last_cert(),
            self.raft.tv == old(self).raft.tv,
            rd.committed_entries@.len() == 0 ==> self.raft.log == old(self).raft.log && self.delivered == old(self).delivered,
            rd.committed_entries@.len() > 0 ==> self.raft.log@@ == old(self).raft.log@@.push(crate::ports::raftrs::surface::bindings::deliver_mark_of(self.commit_since_index))
                && crate::protocol::ghost_log_io::crossed(old(self).delivered@@, self.delivered@@, seq![crate::ports::raftrs::surface::bindings::Delivery::Entries(rd.committed_entries@)]),
            self.commit_since_index >= old(self).commit_since_index,
            self.prev_hs == old(self).prev_hs,
            rd.spec_messages() == old(self).raft.msgs@, // the outbox moves into the LightReady
    {
        let mut rd = LightReady::default();
        let max_size = Some(self.raft.max_committed_size_per_ready);
        // [port, T4-b] `let raft = &mut self.raft` spelled as `self.raft` (a `&mut`
        // local across the writes below is outside what Verus models); T3:
        // `unwrap_or_default()` as a match
        rd.committed_entries = match self
            .raft
            .raft_log
            .next_entries_since(self.commit_since_index, max_size)
        {
            Some(ents) => ents,
            None => Vec::new(),
        };
        // Update raft uncommitted entries size
        let ghost pre = self.raft;
        self.raft.reduce_uncommitted_size(&rd.committed_entries);
        proof {
            assert(self.raft.state_view() == pre.state_view());
            assert(self.raft.match_view() =~= pre.match_view());
            assert(self.raft.votes_view() =~= pre.votes_view());
            assert(self.raft.inv());
        }
        let ghost cursor0 = self.commit_since_index; // [A26-1] the delivery cursor before this hand-out
        if let Some(e) = rd.committed_entries.last() {
            assert!(self.commit_since_index < e.get_index());
            proof {
                // [A10] an entry handed out is applicable; [A12] with a snapshot pending the limit
                // is 0 (B48), so it lies below the persisted position, hence below the snapshot's
                // end (`persisted < offset`)
                assert(e.index <= self.raft.r.raft_log.spec_apply_upper());
                if self.raft.r.raft_log.unstable.snapshot is Some {
                    assert(self.raft.r.raft_log.max_apply_unpersisted_log_limit == 0);
                    assert(self.raft.r.raft_log.spec_apply_upper() <= self.raft.r.raft_log.persisted);
                }
            }
            self.commit_since_index = e.get_index();
            proof {
                // [A26-1] the entries handed out are the replay's, committed, after the cursor
                let ents = rd.committed_entries@;
                let rl = self.raft.r.raft_log;
                let u = self.raft.universe();
                assert(replay(self.raft.log@@) == self.raft.state_view());
                assert forall|i: int| 0 <= i < ents.len() implies {
                    &&& 1 <= (#[trigger] ents[i]).index && ents[i].index as int <= replay(self.raft.log@@).commit_index && ents[i].index as int <= replay(self.raft.log@@).log.len()
                    &&& crate::ports::raftrs::surface::views::entry_view(u, ents[i]) == replay(self.raft.log@@).log[ents[i].index - 1]
                } by {
                    let idx = ents[i].index as int;
                    rl.lemma_view_entry(self.raft.base(), idx);
                    assert(self.raft.log_view()[idx - 1] == crate::ports::raftrs::surface::views::log_entry_of(rl.universe@, rl.spec_term_at(idx), rl.spec_type_at(idx), rl.spec_data_at(idx)));
                }
                assert(crate::ports::raftrs::surface::bindings::delivery_reads(u, crate::ports::raftrs::surface::bindings::Delivery::Entries(ents), replay(self.raft.log@@)));
                assert(ents[ents.len() - 1] == ents.last());
                assert(crate::ports::raftrs::surface::bindings::delivery_follows(crate::ports::raftrs::surface::bindings::Delivery::Entries(ents), cursor0 as int));
            }
            self.deliver(Ghost(crate::ports::raftrs::surface::bindings::Delivery::Entries(rd.committed_entries@)), Ghost(cursor0 as int)); // [A26-1]
        }

        if !self.raft.msgs.is_empty() {
            // [A3] emission: the wire copies leave the node (`wire_ok` is trivial on an empty queue)
            let ghost pre_q = self.raft;
            // [A19] the outbox joins the I/O record: each message was a recorded copy while queued (`wire_ok`)
            let ghost sent0 = self.sent@@;
            rd.messages = self.hand_out();   // [port, SR] `take_vec(&mut self.raft.msgs)` and the I/O record's growth, as the send interface
            proof { assert(self.raft.inv()); }
            proof {
                let u = self.raft.universe();
                assert forall|j: int| 0 <= j < self.sent@@.len() && crate::ports::raftrs::surface::scope_gen::modeled_msg_type((#[trigger] self.sent@@[j]).msg_type) implies
                    crate::ports::raftrs::surface::bindings::comps_recorded_in(self.raft.log@@, u, self.sent@@[j], crate::ports::raftrs::surface::views::msg_view_count(self.sent@@[j])) by {
                    if j >= sent0.len() {
                        let i = j - sent0.len();
                        assert(self.sent@@[j] == pre_q.msgs@[i]);
                        assert(pre_q.wire_msg_ok(pre_q.msgs@[i]));
                    }
                }
                // [A20-2] each names this node as its sender (`wire_msg_ok`), whose rank is `my_id` (`c_bound`)
                self.raft.lemma_node_cert();
                assert forall|j: int| 0 <= j < self.sent@@.len() && crate::ports::raftrs::surface::scope_gen::modeled_msg_type((#[trigger] self.sent@@[j]).msg_type) implies
                    crate::ports::raftrs::coupling::rank(u, self.sent@@[j].from) == self.raft.c@.my_id by {
                    if j >= sent0.len() {
                        let i = j - sent0.len();
                        assert(self.sent@@[j] == pre_q.msgs@[i]);
                        assert(pre_q.wire_msg_ok(pre_q.msgs@[i]));
                    }
                }
            }
        }

        rd
    }
    } // step_contract!

    step_contract! {
    /// Returns the outstanding work that the application needs to handle.
    ///
    /// This includes appending and applying entries or a snapshot, updating the HardState,
    /// and sending messages. The returned `Ready` *MUST* be handled and subsequently
    /// passed back via `advance` or its families. Before that, *DO NOT* call any function like
    /// `step`, `propose`, `campaign` to change internal state.
    ///
    /// [`Self::has_ready`] should be called first to check if it's necessary to handle the ready.
    #[verifier::rlimit(40)] // [A13] the certificate and read-output clauses (default 10 exceeded; 20 exceeded once quinn and delta-rs joined the crate, 2026-11-17)
    pub fn ready(&mut self) -> (rd: Ready)
        requires
            // [0b-0 B23] raft-rs's assertion on a fresh leader: the vote that won was sent after
            // the host persisted its Ready, so no record with entries is still pending
            // ([A10] and no record with a snapshot: a snapshot is installed as a follower)
            (old(self).prev_ss.raft_state != StateRole::Leader && old(self).raft.r.state == StateRole::Leader) ==>
                forall|i: int| 0 <= i < old(self).records@.len() ==>
                    (#[trigger] old(self).records@[i]).last_entry is None && old(self).records@[i].snapshot is None,
        ensures crate::ports::raftrs::surface::bindings::sent_step(old(self).sent@@, self.sent@@, self.raft.universe(), self.raft.log@@), // [8.6] against the log: what was handed out here is recorded
            crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, rd.spec_light_messages()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.records@.len() > 0,
            // [A11 B45] every message this Ready hands out has its sends in the Ready's
            // certificate (the last pending one): a host that sends them only after the
            // Ready is persisted emits nothing a crash could disown
            self.raft.has_ready(),
            forall|i: int| 0 <= i < rd.spec_light_messages().len()
                && crate::ports::raftrs::coupling::modeled_msg_type((#[trigger] rd.spec_light_messages()[i]).msg_type) ==>
                crate::ports::raftrs::coupling::comps_recorded_in(self.raft.last_cert().log, self.raft.universe(),
                    rd.spec_light_messages()[i], crate::ports::raftrs::coupling::msg_view_count(rd.spec_light_messages()[i])),
            // [A13 F2] every read output this Ready hands out is a read the spec completed,
            // witnessed in the Ready's certificate
            crate::ports::raftrs::outputs::read_outs_ok_of(rd.spec_read_states(), self.raft.last_cert().log),
            // [fix F10] (B45) messages that may leave before this Ready is persisted: every Ready from the durable
            // one on, the durable certificate included, carries this Ready's term and vote
            rd.spec_messages().len() > 0 ==> crate::ports::raftrs::certs::tv_early_ok(self.raft.log@@),
            // [B45, M5] and the node is a leader at the Ready's mark (the last entry): a cut for the crash composition
            rd.spec_messages().len() > 0 ==> self.raft.log@@.len() > 0
                && crate::ports::raftrs::certs::is_ready_mark(self.raft.log@@.last())
                && replay(self.raft.log@@.drop_last()).role is Leader,
            // [A26-3b] the record's last element is what this Ready carries to persist, and the pending window is it
            self.handed_out(rd), self.window_as_handed(), self.cert_as_handed(),
    {
        // [port, T4-b] `let raft = &mut self.raft` spelled as `self.raft` below;
        // T3-LO: the Ready counter saturates
        self.max_number = self.max_number.saturating_add(1);
        let mut rd = Ready {
            number: self.max_number,
            ..Default::default()
        };
        let mut rd_record = ReadyRecord {
            number: self.max_number,
            ..Default::default()
        };

        if self.prev_ss.raft_state != StateRole::Leader && self.raft.state == StateRole::Leader {
            // The vote msg which makes this peer become leader has been sent after persisting.
            // So the remaining records must be generated during being candidate which can not
            // have last_entry and snapshot(if so, it should become follower).
            // [port, T3] `drain(..)` as a pop-front loop; `assert_eq!(x, None)` as `is_none()`
            loop
                invariant self.wf(), self.raft == old(self).raft,
                    self.max_number == rd_record.number, // [B45, R2' (c)] the Ready's number, its mark's
                    forall|i: int| 0 <= i < self.records@.len() ==> (#[trigger] self.records@[i]).last_entry is None && self.records@[i].snapshot is None,
                decreases self.records@.len(),
            {
                let record = match self.records.pop_front() { Some(r) => r, None => break };
                assert!(record.last_entry.is_none());
                assert!(record.snapshot.is_none());
            }
            // [A11, A14 H2] the dropped records' marks stay in the log, uncovered: nothing reads them
        }
        let ghost recs0 = self.records@; // [B45, R2' (c)]
        proof {
            assert(self.raft == old(self).raft);
            assert(forall|i: int| 0 <= i < recs0.len() && (#[trigger] recs0[i]).last_entry is Some ==>
                crate::ports::raftrs::certs::record_marked(old(self).raft.log@@, recs0[i].number,
                    recs0[i].last_entry.unwrap().0, recs0[i].last_entry.unwrap().1));
        }

        let ss = self.raft.soft_state();
        if ss != self.prev_ss {
            rd.ss = Some(ss);
        }
        let hs = self.raft.hard_state();
        let ghost hs_g = hs; // [A26-3] the hard state this Ready may carry
        if hs != self.prev_hs {
            if hs.vote != self.prev_hs.vote || hs.term != self.prev_hs.term {
                rd.must_sync = true;
            }
            rd.hs = Some(hs);
        }

        let ghost l_rs = self.raft.log@@; // [A13 F2] the log the read outputs are witnessed in
        if !self.raft.read_states.is_empty() {
            let ghost pre = self.raft;
            rd.read_states = crate::ports::raftrs::shims::take_vec(&mut self.raft.r.read_states);
            proof {
                // [A13 F2] the outputs leave with their witnesses; none wait behind
                assert(pre.read_outs_ok());
                assert(rd.read_states@ == pre.r.read_states@ && pre.log@@ == l_rs);
                assert(crate::ports::raftrs::outputs::read_outs_ok_of(rd.read_states@, l_rs));
                assert(self.raft.r.read_states@ =~= Seq::<ReadState>::empty());
                crate::ports::raftrs::outputs::lemma_read_outs_empty(self.raft.log@@);
                assert(self.raft.state_view() == pre.state_view());
                assert(self.raft.match_view() =~= pre.match_view());
                assert(self.raft.votes_view() =~= pre.votes_view());
                assert(self.raft.inv());
            }
        }

        if let Some(snapshot) = self.raft.raft_log.unstable_snapshot() { // [port, T3] `&<&Option>` pattern flattened
            rd.snapshot = snapshot.clone();
            assert!(self.commit_since_index <= rd.snapshot.get_metadata().index); // [A10] `wf`
            let ghost cursor0 = self.commit_since_index; // [A26-1]
            self.commit_since_index = rd.snapshot.get_metadata().index;
            proof {
                // [A26-1] the snapshot handed to the application is the replay's committed prefix up to its index:
                // with a snapshot pending, the view reads the snapshot's prefix below its index
                let sn = rd.snapshot;
                let rl = self.raft.r.raft_log;
                let n = sn.spec_metadata().index as int;
                assert(replay(self.raft.log@@) == self.raft.state_view());
                assert(rl.unstable.snapshot == Some(sn) || sn.prefix == rl.unstable.snapshot.unwrap().prefix);
                assert forall|k: int| 0 <= k < n implies #[trigger] self.raft.log_view()[k] == sn.prefix@[k] by {
                    assert(self.raft.log_view()[k] == rl.entry_view_at(self.raft.base(), k + 1));
                }
                assert(self.raft.log_view().take(n) =~= sn.prefix@);
                assert(crate::ports::raftrs::surface::bindings::delivery_reads(self.raft.universe(), crate::ports::raftrs::surface::bindings::Delivery::Snapshot(sn), replay(self.raft.log@@)));
            }
            self.deliver(Ghost(crate::ports::raftrs::surface::bindings::Delivery::Snapshot(rd.snapshot)), Ghost(cursor0 as int)); // [A26-1]
            proof { crate::protocol::ghost_log_exec::lemma_grows_concat(old(self).delivered@@, seq![crate::ports::raftrs::surface::bindings::Delivery::Snapshot(rd.snapshot)]); }
            // If there is a snapshot, the latter entries can not be persisted
            // so there is no committed entries.
            proof {
                // [A10] nothing beyond the snapshot is applicable: with a snapshot pending only
                // persisted entries are ([A12] the limit is 0 then, B48), and the persisted
                // position sits below the window that starts after it
                assert(self.raft.r.raft_log.max_apply_unpersisted_log_limit == 0);
                assert(self.raft.r.raft_log.spec_apply_upper() <= self.raft.r.raft_log.persisted);
                assert(self.raft.r.raft_log.persisted < self.raft.r.raft_log.unstable.offset);
            }
            assert!(
                !self.raft
                    .raft_log
                    .has_next_entries_since(self.commit_since_index),
                "has snapshot but also has committed entries since {}",
                self.commit_since_index
            );
            rd_record.snapshot = Some((
                rd.snapshot.get_metadata().index,
                rd.snapshot.get_metadata().term,
            ));
            rd.must_sync = true;
        }

        let ghost l_snap = self.raft.log@@; // [A26-1] the log after the snapshot's delivery mark, if any
        let ghost d_snap = self.delivered@@; // [A26-1] and the application's record there
        proof { crate::protocol::ghost_log_exec::lemma_grows_refl(old(self).delivered@@); assert(crate::protocol::ghost_log_exec::grows(old(self).delivered@@, d_snap)); }
        proof { assert(l_snap == l_rs || (l_snap.len() == l_rs.len() + 1 && l_snap.drop_last() =~= l_rs && crate::protocol::ghost_log_core::is_mark(l_snap.last()))); }
        let ghost rl_e = self.raft.r.raft_log; // [B45, R2' (c)]
        rd.entries = crate::ports::raftrs::shims::slice_to_vec(self.raft.raft_log.unstable_entries()); // [port, T3] `to_vec()`
        if let Some(e) = rd.entries.last() {
            // If the last entry exists, the entries must not empty, vice versa.
            rd.must_sync = true;
            rd_record.last_entry = Some((e.get_index(), e.get_term()));
        }

        let ghost pre_l = self.raft;
        rd.light = self.gen_light_ready();
        proof { crate::protocol::ghost_log_exec::lemma_grows_trans(old(self).delivered@@, d_snap, self.delivered@@); } // [A26-1]
        // [A11] the certificate this Ready hands the host: the log as it stands (closed),
        // its state and hard state; a crash after this Ready is persisted resumes from it
        let ghost pre_cert = self.raft;
        proof {
            // [A13 F2] the log only grew since the outputs were taken
            if rd.read_states@.len() == 0 {
                crate::ports::raftrs::outputs::lemma_read_outs_empty(self.raft.log@@);
                assert(rd.read_states@ =~= Seq::<ReadState>::empty());
            } else {
                assert(crate::ports::raftrs::outputs::read_outs_ok_of(rd.read_states@, l_rs));
                // [A26-1] the log gained at most the two delivery marks since: passive, the witnesses stay
                if l_snap != l_rs {
                    assert(l_snap =~= l_rs.push(l_snap.last()));
                    crate::ports::raftrs::outputs::lemma_read_outs_push_auto(rd.read_states@, l_rs, l_snap.last());
                }
                let l_now = self.raft.log@@;
                if l_now != l_snap {
                    assert(l_now =~= l_snap.push(l_now.last()));
                    crate::ports::raftrs::outputs::lemma_read_outs_push_auto(rd.read_states@, l_snap, l_now.last());
                }
                assert(crate::ports::raftrs::outputs::read_outs_ok_of(rd.read_states@, self.raft.log@@));
            }
            assert(self.raft.log@@.take(pre_l.log@@.len() as int) =~= pre_l.log@@);
        }
        let ghost k = self.raft.cert_now(self.max_number);
        self.raft.ghost_mark_ready(self.max_number);
        // Leader can send messages immediately to make replication concurrently.
        // For more details, check raft thesis 10.2.1.
        // [fix F10] (B45) but not while a Ready that changed the term or the vote is not reported persisted:
        // a crash would restore the older term and vote while the messages carry the newer (Finding 10)
        rd.is_persisted_msg = self.raft.state != StateRole::Leader || self.raft.tv.pending.is_some();
        proof {
            if !rd.is_persisted_msg {
                crate::ports::raftrs::certs::lemma_b45_early(self.raft.log@@, self.raft.c@.my_id, self.raft.tv.term, self.raft.tv.vote);
                // [B45, M5] the mark just pushed, on the leader's state
                assert(self.raft.log@@.drop_last() =~= pre_cert.log@@);
                assert(replay(pre_cert.log@@) == pre_cert.state_view());
                assert(pre_cert.r.state == StateRole::Leader);
            }
        }
        proof {
            assert(self.raft.last_cert() == k);
            // [A11 B45] the outbox this Ready carries was recorded in its certificate
            assert forall|i: int| 0 <= i < rd.spec_light_messages().len()
                && crate::ports::raftrs::coupling::modeled_msg_type((#[trigger] rd.spec_light_messages()[i]).msg_type) implies
                crate::ports::raftrs::coupling::comps_recorded_in(self.raft.last_cert().log, self.raft.universe(),
                    rd.spec_light_messages()[i], crate::ports::raftrs::coupling::msg_view_count(rd.spec_light_messages()[i])) by {
                assert(rd.spec_light_messages()[i] == pre_l.msgs@[i]);
                assert(pre_l.wire_msg_ok(pre_l.msgs@[i]));
                // [A26-1] recorded before the delivery mark, so in the certificate after it
                crate::ports::raftrs::coupling::lemma_comps_recorded_prefix(pre_l.log@@, pre_cert.log@@, self.raft.universe(),
                    pre_l.msgs@[i], crate::ports::raftrs::coupling::msg_view_count(pre_l.msgs@[i]));
            }
        }
        proof {
            // [A13 F2] the outputs are witnessed in the certificate just pushed
            assert(self.raft.last_cert() == k);
            assert(rd.spec_read_states() == rd.read_states@);
            assert(crate::ports::raftrs::outputs::read_outs_ok_of(rd.spec_read_states(), self.raft.last_cert().log));
        }
        proof {
            // [A26-1] the log grew by the delivery marks and the Ready's mark: step by step
            let l0 = old(self).raft.log@@;
            let l2 = pre_cert.log@@;
            assert(l0 == l_rs);
            if l_snap == l0 { crate::protocol::Raft::ghost_log::lemma_log_grows_refl(l0); } else { assert(l_snap =~= l0.push(l_snap.last())); crate::protocol::Raft::ghost_log::lemma_log_grows_push(l0, l_snap.last()); }
            if l2 == l_snap { crate::protocol::Raft::ghost_log::lemma_log_grows_refl(l_snap); } else { assert(l2 =~= l_snap.push(l2.last())); crate::protocol::Raft::ghost_log::lemma_log_grows_push(l_snap, l2.last()); }
            crate::protocol::Raft::ghost_log::lemma_log_grows_trans(l0, l_snap, l2);
            crate::protocol::Raft::ghost_log::lemma_log_grows_push(l2, crate::ports::raftrs::certs::ready_mark_of(pre_cert.spec_hard_state(), self.max_number));
            crate::protocol::Raft::ghost_log::lemma_log_grows_trans(l0, l2, self.raft.log@@);
        }
        // [A26-3] what this Ready hands the host to persist crosses, at the mark just recorded
        let ghost px = crate::ports::raftrs::surface::bindings::Persist {
            number: self.max_number, entries: rd.entries@, hs: rd.hs,
            snapshot: if pre_cert.r.raft_log.unstable.snapshot is Some { Some(rd.snapshot) } else { None },
            commit: None,
        };
        let ghost st_mid = self.stored@@;
        proof {
            assert(rd.entries@ == pre_cert.r.raft_log.unstable.entries@);
            // the node's term, vote and commit index did not move since the hard state was read
            assert(pre_cert.r.term == old(self).raft.r.term && pre_cert.r.vote == old(self).raft.r.vote
                && pre_cert.r.raft_log.committed == old(self).raft.r.raft_log.committed);
            assert(hs_g == old(self).raft.spec_hard_state());
            assert(rd.hs is Some ==> rd.hs.unwrap() == hs_g);
            assert(pre_cert.spec_hard_state() == hs_g);
            Self::lemma_ready_persist_reads(pre_cert, px);
            let l = self.raft.log@@;
            assert(l.take(l.len() - 1) =~= pre_cert.log@@);
            assert(crate::ports::raftrs::surface::bindings::persist_at(self.raft.universe(), px, l, l.len() - 1));
            crate::ports::raftrs::outputs::lemma_stored_ok_grow(st_mid, self.raft.universe(), pre_cert.log@@, l);
            crate::protocol::ghost_log_exec::lemma_grows_concat(st_mid, seq![px]);
        }
        self.persist_out(Ghost(px));
        proof { crate::protocol::ghost_log_exec::lemma_grows_trans(old(self).stored@@, st_mid, self.stored@@); }
        proof {
            // [A26-3b] the element just recorded is the Ready's, and the window is it
            Self::lemma_handed_push(st_mid, px, pre_cert.r.raft_log.unstable.snapshot, rd.snapshot);
            Self::lemma_handed_cert(self.raft.last_cert(), replay(self.raft.log@@), self.raft.spec_hard_state(), st_mid, px);
            assert(self.raft.r.raft_log == pre_cert.r.raft_log);
        }
        proof {
            // [B45, R2' (c)] the earlier records keep their marks: the log only grew
            assert(self.records@ == recs0);
            assert(crate::protocol::Raft::ghost_log::log_grows(old(self).raft.log@@, self.raft.log@@));
            assert forall|i: int| 0 <= i < recs0.len() && (#[trigger] recs0[i]).last_entry is Some implies
                crate::ports::raftrs::certs::record_marked(self.raft.log@@, recs0[i].number,
                    recs0[i].last_entry.unwrap().0, recs0[i].last_entry.unwrap().1) by {
                crate::ports::raftrs::certs::lemma_record_marked_grow(old(self).raft.log@@, self.raft.log@@, recs0[i].number,
                    recs0[i].last_entry.unwrap().0, recs0[i].last_entry.unwrap().1);
            }
        }
        proof {
            // [B45, R2' (c)] the record's last entry ends the log of its mark's certificate
            if rd_record.last_entry is Some {
                let idx = rd_record.last_entry.unwrap().0;
                let tm = rd_record.last_entry.unwrap().1;
                let rl = pre_cert.r.raft_log;
                assert(rl == rl_e);
                assert(rd.entries@ == rl.unstable.entries@ && rd.entries@.len() > 0);
                assert(idx == rl.unstable.entries@.last().index && tm == rl.unstable.entries@.last().term);
                assert(rl.unstable.entries@[rl.unstable.entries@.len() - 1].index == rl.unstable.offset + rl.unstable.entries@.len() - 1);
                assert(rl.spec_last_index() == idx as int);
                assert(pre_cert.log_view().len() == idx as int);
                assert(rl.compacted_floor() < idx as int);
                assert(pre_cert.log_view()[idx - 1] == rl.entry_view_at(pre_cert.base(), idx as int));
                assert(rl.spec_term_at(idx as int) == tm as int);
                assert(pre_cert.log_view()[idx - 1].term == tm as int);
                assert(replay(pre_cert.log@@) == pre_cert.state_view());
                crate::ports::raftrs::certs::lemma_record_marked_push(pre_cert.log@@, pre_cert.spec_hard_state(), self.max_number,
                    replay(pre_cert.log@@), idx, tm);
                assert(self.raft.log@@ == pre_cert.log@@.push(crate::ports::raftrs::certs::ready_mark_of(pre_cert.spec_hard_state(), self.max_number)));
                assert(rd_record.number == self.max_number);
                assert(crate::ports::raftrs::certs::record_marked(self.raft.log@@, rd_record.number, idx, tm));
            }
        }
        self.records.push_back(rd_record);
        proof {
            assert(self.records@ == recs0.push(rd_record));
            assert forall|i: int| 0 <= i < self.records@.len() && (#[trigger] self.records@[i]).last_entry is Some implies
                crate::ports::raftrs::certs::record_marked(self.raft.log@@, self.records@[i].number,
                    self.records@[i].last_entry.unwrap().0, self.records@[i].last_entry.unwrap().1) by {
                if i < recs0.len() { assert(self.records@[i] == recs0[i]); } else { assert(self.records@[i] == rd_record); }
            }
        }
        rd
    }
    } // step_contract!

    /// HasReady called when RawNode user need to check if any Ready pending.
    pub fn has_ready(&self) -> bool
        requires self.wf(),
        ensures true,
    {
        let raft = &self.raft;
        if !raft.msgs.is_empty() {
            return true;
        }

        if raft.soft_state() != self.prev_ss {
            return true;
        }
        if raft.hard_state() != self.prev_hs {
            return true;
        }

        if !raft.read_states.is_empty() {
            return true;
        }

        if !raft.raft_log.unstable_entries().is_empty() {
            return true;
        }

        // [port, T3] `is_some_and(closure)` as a match
        if match self.snap() { Some(s) => !s.is_empty(), None => false } {
            return true;
        }

        if raft
            .raft_log
            .has_next_entries_since(self.commit_since_index)
        {
            return true;
        }

        false
    }

    step_contract! {
    #[verifier::rlimit(60)] // [A10] the snapshot record's two-step stabilization (stable_snap, stable_entries)
    fn commit_ready(&mut self, rd: Ready)
        requires old(self).persist_contract(), old(self).ready_matches(rd), // [0b-0]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] a helper that does no I/O
            self.raft.prs.conf == old(self).raft.prs.conf, self.records == old(self).records,
            // [0b-0] what `advance_append` compares afterwards
            self.raft.r == (RaftCore { raft_log: self.raft.r.raft_log, ..old(self).raft.r }),
            self.raft.r.raft_log.committed == old(self).raft.r.raft_log.committed,
            self.raft.r.raft_log.applied == old(self).raft.r.raft_log.applied,
            self.raft.msgs == old(self).raft.msgs,
            self.commit_since_index == old(self).commit_since_index,
            self.prev_hs == old(self).raft.spec_hard_state(),
            self.raft.log_view() == old(self).raft.log_view(), self.raft.log == old(self).raft.log, // [A9] (the ghost log is untouched, so `conf_g()` is)
            // [A10] the window only moves up, and no snapshot is pending afterwards
            self.raft.r.raft_log.unstable.offset >= old(self).raft.r.raft_log.unstable.offset,
            self.raft.r.raft_log.unstable.snapshot is None,
    {
        if let Some(ss) = rd.ss {
            self.prev_ss = ss;
        }
        if let Some(hs) = rd.hs {
            self.prev_hs = hs;
        }
        let rd_record = &self.records[self.records.len() - 1]; // [port, T3] `back().unwrap()` (no `back` spec)
        assert!(rd_record.number == rd.number);
        let ghost pre = self.raft;
        let raft = &mut self.raft;
        if let Some((index, _)) = rd_record.snapshot {
            raft.r.raft_log.stable_snap(index);
            proof {
                // what `stable_entries` asks for: the window still matches (`stable_snap` keeps it)
                if pre.r.raft_log.persisted_window_matches() { assert(raft.r.raft_log.persisted_window_matches()); }
                assert(raft.log_view() == pre.log_view());
            }
        }
        if let Some((index, term)) = rd_record.last_entry {
            raft.r.raft_log.stable_entries(index, term);
        }
        proof {
            assert(self.raft.log_view() == pre.log_view());
            assert(self.raft.state_view() == pre.state_view());
            assert(self.raft.match_view() =~= pre.match_view());
            assert(self.raft.votes_view() =~= pre.votes_view());
            assert(self.raft.gate_base());
            assert(self.raft.gate_role());
            assert(self.raft.wf());
            assert(self.raft.inv());
        }
    }
    } // step_contract!

    step_contract! {
    fn commit_apply(&mut self, applied: u64)
        requires old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(),
            old(self).raft.r.raft_log.applied <= applied <= old(self).commit_since_index, // [0b-0]
            old(self).raft.apply_ok(applied as int), // [A9]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] a helper that does no I/O
            crate::ports::raftrs::certs::marks_kept(old(self).raft.log@@, self.raft.log@@), // [A14 H2]
            self.prev_hs == old(self).prev_hs, self.raft.universe == old(self).raft.universe, // [A13 F3]
    {
        self.raft.commit_apply(applied);
    }
    } // step_contract!

    step_contract! {
    /// Notifies that the ready of this number has been persisted.
    ///
    /// Since Ready must be persisted in order, calling this function implicitly means
    /// all readies with numbers smaller than this one have been persisted.
    ///
    /// [`Self::has_ready`] and [`Self::ready`] should be called later to handle further
    /// updates that become valid after ready being persisted.
    pub fn on_persist_ready(&mut self, number: u64)
        requires old(self).snap_records_ok(), // [A10 B43]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.raft.prs.conf == old(self).raft.prs.conf,
            // [0b-0] see `Raft::on_persist_entries`
            self.raft.r.state == old(self).raft.r.state, self.raft.r.term == old(self).raft.r.term,
            self.raft.r.vote == old(self).raft.r.vote,
            self.raft.r.raft_log.committed >= old(self).raft.r.raft_log.committed,
            self.raft.r.raft_log.applied == old(self).raft.r.raft_log.applied,
            old(self).raft.r.state != StateRole::Leader ==> self.raft.msgs == old(self).raft.msgs,
            self.raft.log_view() == old(self).raft.log_view(), self.raft.conf_g() == old(self).raft.conf_g(), // [A9]
            self.commit_since_index == old(self).commit_since_index,
            self.prev_hs == old(self).prev_hs,
            crate::protocol::ghost_log_io::crossed(old(self).reported@@, self.reported@@, seq![number]), // [A26-3b] the report is on the record
    {
        let (mut index, mut term) = (0, 0);
        let mut snap_index = 0;
        let ghost mut nr: u64 = 0; // [B45, R2' (P3)] the number of the record `(index, term)` came from
        // [port, T3] `while let Some(record) = self.records.front()` (no `front` spec) as an indexed loop
        loop
            invariant self.wf(), self.snap_records_ok(),
                // [A11] only the persistence bookkeeping moves in the loop
                self.raft == old(self).raft, self.reported == old(self).reported,
                // [A10] a snapshot record popped names a position `on_persist_snap` accepts
                snap_index != 0 ==> snap_index <= self.raft.r.raft_log.committed && snap_index < self.raft.r.raft_log.unstable.offset,
                // [B45, R2' (P3)] the entry to persist is a popped record's, reported, with its mark in the log
                index != 0 ==> nr <= number && crate::ports::raftrs::certs::record_marked(self.raft.log@@, nr, index, term),
            decreases self.records@.len(),
        {
            if self.records.len() == 0 {
                break;
            }
            if self.records[0].number > number {
                break;
            }
            let ghost recs0 = self.records@;
            let record = self.records.pop_front().unwrap();
            proof {
                assert(record == recs0[0]);
                assert(record.last_entry is Some ==> crate::ports::raftrs::certs::record_marked(self.raft.log@@,
                    record.number, record.last_entry.unwrap().0, record.last_entry.unwrap().1));
            }

            if let Some((i, _)) = record.snapshot {
                snap_index = i;
                index = 0;
                term = 0;
            }

            if let Some((i, t)) = record.last_entry {
                index = i;
                term = t;
                proof { nr = record.number; }
            }
        }
        // [A11, A14 H2] the report is recorded: every `Ready` mark numbered up to it is
        // covered, and the durable certificate is the last of them (a Ready's, or its
        // LightReady's: `durable_cert`)
        let ghost l0 = self.raft.log@@;
        let ghost rp0 = self.reported@@;
        self.raft.ghost_mark_persisted(number);
        self.report_in(number); // [A26-3b] the report crosses, at its mark
        proof { crate::protocol::ghost_log_exec::lemma_grows_concat(rp0, seq![number]); }
        proof {
            // [B45, R2' (P3)] the popped record's mark is covered now
            if index != 0 {
                crate::ports::raftrs::certs::lemma_persisted_witness_report(l0, number, nr, index, term);
            }
        }
        let ghost l1 = self.raft.log@@;
        if snap_index != 0 {
            self.raft.on_persist_snap(snap_index);
        }
        proof {
            if index != 0 {
                crate::ports::raftrs::certs::lemma_persisted_witness_grow(l1, self.raft.log@@, index, term as int);
            }
        }
        if index != 0 {
            self.raft.on_persist_entries(index, term);
        }
    }
    } // step_contract!

    /// Advances the ready after fully processing it.
    ///
    /// Fully processing a ready requires to persist snapshot, entries and hard states, apply all
    /// committed entries, send all messages.
    ///
    /// Returns the LightReady that contains commit index, committed entries and messages. [`LightReady`]
    /// contains updates that are only valid after persisting last ready. It should also be fully processed.
    /// Then [`Self::advance_apply`] or [`Self::advance_apply_to`] should be used later to update applying
    /// progress.
    /// [A13 F3, B45] A LightReady's certificate: the last pending one records its messages and
    /// carries the hard state with its commit index (what the host stores before sending them).
    pub open spec fn light_certified(&self, light: LightReady) -> bool {
        &&& self.raft.has_ready()
        &&& self.raft.last_cert().durable == self.prev_hs
        &&& forall|i: int| 0 <= i < light.spec_messages().len()
                && crate::ports::raftrs::coupling::modeled_msg_type((#[trigger] light.spec_messages()[i]).msg_type) ==>
                crate::ports::raftrs::coupling::comps_recorded_in(self.raft.last_cert().log, self.raft.universe(),
                    light.spec_messages()[i], crate::ports::raftrs::coupling::msg_view_count(light.spec_messages()[i]))
    }

    step_contract! {
    pub fn advance(&mut self, rd: Ready) -> (light: LightReady)
        requires old(self).persist_contract(), old(self).snap_records_ok(), // [A10 B43]
            old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(), // [A9-2]
            old(self).ready_matches(rd), // [0b-0]
            // [A9] the host applied every configuration entry the Readies handed it
            // (`apply_conf_change`, in log order) before advancing
            old(self).raft.apply_ok(old(self).commit_since_index as int),
        ensures crate::ports::raftrs::surface::bindings::sent_step(old(self).sent@@, self.sent@@, self.raft.universe(), self.raft.log@@), // [8.6] against the log: what was handed out here is recorded
            crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, light.spec_messages()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.light_certified(light), // [A13 F3]
    {
        let applied = self.commit_since_index;
        let light_rd = self.advance_append(rd);
        self.advance_apply_to(applied);
        light_rd
    }
    } // step_contract!

    step_contract! {
    /// Advances the ready without applying committed entries. [`Self::advance_apply`] or
    /// [`Self::advance_apply_to`] should be used later to update applying progress.
    ///
    /// Returns the LightReady that contains commit index, committed entries and messages.
    ///
    /// Since Ready must be persisted in order, calling this function implicitly means
    /// all ready collected before have been persisted.
    #[inline]
    pub fn advance_append(&mut self, rd: Ready) -> (light: LightReady)
        requires old(self).persist_contract(), old(self).ready_matches(rd), // [0b-0]
            old(self).snap_records_ok(), // [A10 B43]
        ensures crate::ports::raftrs::surface::bindings::sent_step(old(self).sent@@, self.sent@@, self.raft.universe(), self.raft.log@@), // [8.6] against the log: what was handed out here is recorded
            crate::protocol::ghost_log_io::sent_gains(old(self).sent@@, self.sent@@, light.spec_messages()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            self.raft.prs.conf == old(self).raft.prs.conf,
            // [A13 F3, B45] the LightReady has a certificate of its own (the last pending one):
            // its messages are recorded in it, and it carries the hard state with the LightReady's
            // commit index; a host that stores that commit index before sending the messages
            // (raft-rs's documented order) emits nothing a crash could disown
            self.raft.has_ready(),
            self.raft.last_cert().durable == self.prev_hs,
            forall|i: int| 0 <= i < light.spec_messages().len()
                && crate::ports::raftrs::coupling::modeled_msg_type((#[trigger] light.spec_messages()[i]).msg_type) ==>
                crate::ports::raftrs::coupling::comps_recorded_in(self.raft.last_cert().log, self.raft.universe(),
                    light.spec_messages()[i], crate::ports::raftrs::coupling::msg_view_count(light.spec_messages()[i])),
            // [0b-0] for `advance`: the apply cursor only moves up, nothing is applied here
            self.raft.r.raft_log.applied == old(self).raft.r.raft_log.applied,
            // [A9-2] for `advance`'s automatic-leave headroom: the role and the log's end stay
            self.raft.r.state == old(self).raft.r.state,
            self.raft.r.raft_log.spec_last_index() == old(self).raft.r.raft_log.spec_last_index(),
            self.commit_since_index >= old(self).commit_since_index,
            self.raft.log_view() == old(self).raft.log_view(), self.raft.conf_g() == old(self).raft.conf_g(), // [A9]
    {
        self.commit_ready(rd);
        proof { assert(self.snap_records_ok()); } // [A10 B43] kept: the window only moved up
        self.on_persist_ready(self.max_number);
        let ghost pre_l = self.raft;
        let mut light_rd = self.gen_light_ready();
        if self.raft.state != StateRole::Leader && !light_rd.messages().is_empty() {
            fatal!(self.raft.logger, "not leader but has new msg after advance");
        }
        // Set commit index if it's updated
        let hard_state = self.raft.hard_state();
        if hard_state.commit > self.prev_hs.commit {
            light_rd.commit_index = Some(hard_state.commit);
            self.prev_hs.commit = hard_state.commit;
        } else {
            assert!(hard_state.commit == self.prev_hs.commit);
            light_rd.commit_index = None;
        }
        assert_eq!(hard_state, self.prev_hs, "hard state != prev_hs");
        proof {
            // [A9-2] the log's end is its view's length
            assert(self.raft.log_view().len() == self.raft.r.raft_log.spec_last_index() as nat);
            assert(old(self).raft.log_view().len() == old(self).raft.r.raft_log.spec_last_index() as nat);
        }
        // [A13 F3] the LightReady's certificate: the log as it stands (closed), its state and
        // the hard state with the new commit index
        let ghost pre_cert = self.raft;
        let ghost k = self.raft.cert_now(self.max_number);
        let ghost st_mid = self.stored@@; // [A26-3]
        self.raft.ghost_mark_ready(self.max_number);
        // [A26-3] the LightReady's commit index crosses, at the mark just recorded
        let ghost px = crate::ports::raftrs::surface::bindings::Persist { number: self.max_number, entries: Seq::<Entry>::empty(), hs: None, snapshot: None, commit: light_rd.commit_index };
        proof {
            let l = self.raft.log@@;
            assert(l.take(l.len() - 1) =~= pre_cert.log@@);
            assert(replay(pre_cert.log@@) == pre_cert.state_view());
            assert(crate::ports::raftrs::surface::bindings::persist_reads(self.raft.universe(), px, replay(pre_cert.log@@)));
            assert(crate::ports::raftrs::surface::bindings::persist_at(self.raft.universe(), px, l, l.len() - 1));
            crate::protocol::Raft::ghost_log::lemma_log_grows_push(pre_cert.log@@, l.last());
            assert(l =~= pre_cert.log@@.push(l.last()));
            crate::ports::raftrs::outputs::lemma_stored_ok_grow(st_mid, self.raft.universe(), pre_cert.log@@, l);
            crate::protocol::ghost_log_exec::lemma_grows_concat(st_mid, seq![px]);
        }
        self.persist_out(Ghost(px));
        proof { crate::protocol::ghost_log_exec::lemma_grows_trans(old(self).stored@@, st_mid, self.stored@@); }
        proof {
            assert(self.raft.last_cert() == k);
            assert(k.durable == self.prev_hs);
            assert forall|i: int| 0 <= i < light_rd.spec_messages().len()
                && crate::ports::raftrs::coupling::modeled_msg_type((#[trigger] light_rd.spec_messages()[i]).msg_type) implies
                crate::ports::raftrs::coupling::comps_recorded_in(self.raft.last_cert().log, self.raft.universe(),
                    light_rd.spec_messages()[i], crate::ports::raftrs::coupling::msg_view_count(light_rd.spec_messages()[i])) by {
                assert(light_rd.spec_messages()[i] == pre_l.msgs@[i]);
                assert(pre_l.wire_msg_ok(pre_l.msgs@[i]));
                // [A26-1] recorded before the delivery mark, so in the certificate after it
                assert(pre_cert.log@@.take(pre_l.log@@.len() as int) =~= pre_l.log@@);
                crate::ports::raftrs::coupling::lemma_comps_recorded_prefix(pre_l.log@@, pre_cert.log@@, self.raft.universe(),
                    pre_l.msgs@[i], crate::ports::raftrs::coupling::msg_view_count(pre_l.msgs@[i]));
            }
        }
        light_rd
    }
    } // step_contract!

    step_contract! {
    /// Same as [`Self::advance_append`] except that it allows to only store the updates in cache.
    /// [`Self::on_persist_ready`] should be used later to update the persisting progress.
    ///
    /// Raft works on an assumption persisted updates should not be lost, which usually requires expensive
    /// operations like `fsync`. `advance_append_async` allows you to control the rate of such operations and
    /// get a reasonable batch size. However, it's still required that the updates can be read by raft from the
    /// `Storage` trait before calling `advance_append_async`.
    #[inline]
    pub fn advance_append_async(&mut self, rd: Ready)
        requires old(self).persist_contract(), old(self).ready_matches(rd), // [0b-0]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.commit_ready(rd);
    }
    } // step_contract!

    step_contract! {
    /// Advance apply to the index of the last committed entries given before.
    #[inline]
    pub fn advance_apply(&mut self)
        requires old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(),
            old(self).raft.apply_ok(old(self).commit_since_index as int), // [A9]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.commit_apply(self.commit_since_index);
    }
    } // step_contract!

    step_contract! {
    /// Advance apply to the passed index.
    #[inline]
    pub fn advance_apply_to(&mut self, applied: u64)
        requires old(self).raft.prs.conf.auto_leave && old(self).raft.r.state == StateRole::Leader ==> old(self).raft.index_headroom(),
            // [0b-0] raft-rs's `applied_to` contract: a monotone apply, at most up to what
            // this node has handed out
            old(self).raft.r.raft_log.applied <= applied <= old(self).commit_since_index,
            old(self).raft.apply_ok(applied as int), // [A9]
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            crate::ports::raftrs::certs::marks_kept(old(self).raft.log@@, self.raft.log@@), // [A14 H2]
            self.prev_hs == old(self).prev_hs, self.raft.universe == old(self).raft.universe, // [A13 F3]
    {
        self.commit_apply(applied);
    }
    } // step_contract!

    step_contract! {
    /// [A9] `apply_conf_change` for the verified region: the change is a
    /// `ConfChangeV2` (a v1 change is converted by the generic entry point).
    /// The certificate covers hosts that apply committed configuration
    /// entries through it, in log order, before advancing (`apply_pre`).
    pub fn apply_conf_change_v2(&mut self, cc: &ConfChangeV2) -> (r: Result<ConfState>)
        requires old(self).raft.apply_pre(*cc),
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            // [A9-2] accepted exactly when the spec's change applies to the applied configuration
            r is Ok <==> crate::protocol::Raft::raft::change_applies(old(self).raft.config_view(), old(self).raft.outgoing_view(),
                crate::ports::raftrs::alpha::gated_cc_view(old(self).raft.universe(), crate::ports::raftrs::alpha::cc_v2_view(*cc))),
    {
        self.raft.apply_conf_change(cc)
    }
    } // step_contract!

    /// Grabs the snapshot from the raft if available.
    #[inline]
    pub fn snap(&self) -> Option<&Snapshot> {
        self.raft.snap()
    }

}

} // verus!

impl<T: Storage> RawNode<T> {
    /// Status returns the current status of the given group.
    #[inline]
    pub fn status(&self) -> Status<'_> {
        Status::new(&self.raft)
    }
}

verus! {

impl<T: Storage> RawNode<T> {


    step_contract! {
    /// ReportUnreachable reports the given node is not reachable for the last send.
    pub fn report_unreachable(&mut self, id: u64)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgUnreachable);
        m.from = id;
        // we don't care if it is ok actually
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        let _ = self.raft.step(m);
    }
    } // step_contract!

    step_contract! {
    /// ReportSnapshot reports the status of the sent snapshot.
    /// [A10] Inside the gate: a local MsgSnapStatus (progress-only at the leader).
    pub fn report_snapshot(&mut self, id: u64, status: SnapshotStatus)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        let rej = status == SnapshotStatus::Failure;
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgSnapStatus);
        m.from = id;
        m.reject = rej;
        // we don't care if it is ok actually
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        let _ = self.raft.step(m);
    }
    } // step_contract!

    step_contract! {
    /// Request a snapshot from a leader.
    /// The snapshot's index must be greater or equal to the request_index (last_index) or
    /// the leader's term must be greater than the request term (last_index's term).
    pub fn request_snapshot(&mut self) -> Result<()>
        requires outside_gate(),
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.raft.request_snapshot()
    }
    } // step_contract!

    step_contract! {
    /// TransferLeader tries to transfer leadership to the given transferee.
    // [A7-4] inside the gate: a local MsgTransferLeader (term 0) naming the transferee
    pub fn transfer_leader(&mut self, transferee: u64)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgTransferLeader);
        m.from = transferee;
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        let _ = self.raft.step(m);
    }
    } // step_contract!

    step_contract! {
    /// ReadIndex requests a read state. The read state will be set in ready.
    /// Read State has a read index. Once the application advances further than the read
    /// index, any linearizable read requests issued before the read request can be
    /// processed safely. The read state will have the same rctx attached.
    // [A8] Inside the gate: a non-empty context (B32). [fix F9] Any context, repeated or
    // not (B31 deleted): a leader names fewer than 2^64 reads in a term.
    pub fn read_index(&mut self, rctx: Vec<u8>) // [port, T2] `impl Into<Bytes>` taken as the `Vec<u8>` callers pass
        requires
            rctx@.len() > 0,
            old(self).raft.r.state == StateRole::Leader ==> old(self).raft.r.read_only.next_id < u64::MAX,
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
            crate::protocol::ghost_log_io::crossed(old(self).requested@@, self.requested@@, seq![crate::ports::raftrs::surface::bindings::Request::Read { ctx: rctx@ }]), // [A26-4] the read's context is on the record
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgReadIndex);
        let mut e = Entry::default();
        let ghost rq0 = self.requested@@;
        self.request_in(Ghost(crate::ports::raftrs::surface::bindings::Request::Read { ctx: rctx@ })); // [A26-4] the context crosses
        proof { crate::protocol::ghost_log_exec::lemma_grows_concat(rq0, seq![crate::ports::raftrs::surface::bindings::Request::Read { ctx: rctx@ }]); }
        e.set_data(rctx); // [port, T2] `rctx.into()`: the reference-counted payload
        m.set_entries(vec![e]); // [port, T2] `.into()`: already a Vec<Entry>
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        let _ = self.raft.step(m);
    }
    } // step_contract!

    /// Returns the store as an immutable reference.
    #[inline]
    pub fn store(&self) -> &T {
        self.raft.store()
    }

}

} // verus!

impl<T: Storage> RawNode<T> {
    /// Returns the store as a mutable reference.
    #[inline]
    pub fn mut_store(&mut self) -> &mut T {
        self.raft.mut_store()
    }
}

verus! {

impl<T: Storage> RawNode<T> {


    step_contract! {
    /// Set whether skip broadcast empty commit messages at runtime.
    #[inline]
    // [A3] `batch_append` is a gate flag: outside the gate. [A9+] `skip_bcast_commit` is inside
    // (skipping a broadcast only sends less)
    pub fn skip_bcast_commit(&mut self, skip: bool)
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.raft.skip_bcast_commit(skip)
    }
    } // step_contract!

    step_contract! {
    /// Set whether to batch append msg at runtime.
    #[inline]
    pub fn set_batch_append(&mut self, batch_append: bool)
        requires outside_gate(),
        ensures crate::protocol::ghost_log_io::sent_same(old(self).sent@@, self.sent@@), crate::protocol::ghost_log_io::recvd_same(old(self).recvd@@, self.recvd@@), // [A24] IOMatch at the step: what crossed
    {
        self.raft.set_batch_append(batch_append)
    }
    } // step_contract!
}

} // verus!

#[cfg(test)]
mod test {
    use crate::ports::raftrs::eraftpb::MessageType;

    use super::is_local_msg;

    #[test]
    fn test_is_local_msg() {
        let tests = vec![
            (MessageType::MsgHup, true),
            (MessageType::MsgBeat, true),
            (MessageType::MsgUnreachable, true),
            (MessageType::MsgSnapStatus, true),
            (MessageType::MsgCheckQuorum, true),
            (MessageType::MsgPropose, false),
            (MessageType::MsgAppend, false),
            (MessageType::MsgAppendResponse, false),
            (MessageType::MsgRequestVote, false),
            (MessageType::MsgRequestVoteResponse, false),
            (MessageType::MsgSnapshot, false),
            (MessageType::MsgHeartbeat, false),
            (MessageType::MsgHeartbeatResponse, false),
            (MessageType::MsgTransferLeader, false),
            (MessageType::MsgTimeoutNow, false),
            (MessageType::MsgReadIndex, false),
            (MessageType::MsgReadIndexResp, false),
            (MessageType::MsgRequestPreVote, false),
            (MessageType::MsgRequestPreVoteResponse, false),
        ];
        for (msg_type, result) in tests {
            assert_eq!(is_local_msg(msg_type), result);
        }
    }
}
