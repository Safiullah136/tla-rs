//! [port, A3] The abstraction vocabulary shared by the port's contracts and
//! the ghost-log coupling: how a concrete raft-rs log entry is read as the
//! spec's `LLogEntry`. Port-owned file (audit §4.0), no raft-rs counterpart.

use vstd::prelude::*;
use crate::ports::raftrs::eraftpb::Entry;
use crate::protocol::Raft::types::{LLogEntry, LConfChange};

verus! {

/// The spec's command value of a payload. Left uninterpreted: the
/// refinement only needs one fixed reading of the bytes, used consistently
/// on both ends (a leader's `ClientRequest { value }` and every follower's
/// copy of the entry read the same bytes). The stage-2 harness restricts
/// payloads to 8-byte little-endian u64s; nothing here depends on that.
pub uninterp spec fn value_view(data: Seq<u8>) -> int;

/// [A9] The membership change a concrete entry carries. Inside the gate an
/// entry is a command (NoChange): configuration entries enter with A9's port
/// work, which decodes the ConfChange payload here.
pub open spec fn entry_change_view(e: Entry) -> LConfChange {
    LConfChange::NoChange /* [A9 TODO: decode EntryConfChange] */
}

/// A concrete entry as the spec sees it: its term and the value of its bytes.
pub open spec fn entry_view(e: Entry) -> LLogEntry {
    LLogEntry { term: e.term as int, value: value_view(e.data@), change: entry_change_view(e) }
}

/// A run of concrete entries as a spec log fragment.
pub open spec fn ents_view(ents: Seq<Entry>) -> Seq<LLogEntry> {
    ents.map_values(|e: Entry| entry_view(e))
}

} // verus!
