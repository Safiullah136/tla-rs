//! Port of raft-rs's protobuf layer (crate `raft-proto`, `proto/eraftpb.proto`,
//! pinned: third_party/raft-rs.lock) as plain Rust structs.
//!
//! Transformation class T2 (audit doc §2). Design: the structs keep the
//! proto field names as `pub` fields (raft-rs already reads most of them
//! directly), and this file additionally supplies the protobuf-generated
//! accessor surface the sources call (`get_msg_type`, `take_entries`,
//! `mut_metadata`, ...), so call sites stay verbatim. Singular message
//! fields are `Option<_>` with prost/rust-protobuf "present" semantics;
//! their getters return a static default when absent, as generated code
//! does. `compute_size` reproduces the protobuf3 wire size exactly (varint
//! tags/lengths, defaults omitted) so that `util::limit_size` batches
//! identically to the original -- the differential test depends on it.
//!
//! ConfChange (de)serialisation (`write_to_bytes` / `merge_from_bytes`)
//! is only reachable through the membership-change path, which is gated
//! (audit §3.2); it uses a fixed little-endian layout, not protobuf.

use std::borrow::Cow;
use vstd::prelude::*;

// ---------------------------------------------------------------------
// Static proto defaults (read only from external_body getter bodies) and
// wire-size helpers (protobuf3 encoding rules). Plain Rust: called only
// from the trusted `compute_size` bodies.
// ---------------------------------------------------------------------

static CONF_STATE_DEFAULT: ConfState = ConfState {
    voters: Vec::new(),
    learners: Vec::new(),
    voters_outgoing: Vec::new(),
    learners_next: Vec::new(),
    auto_leave: false,
};
static SNAPSHOT_METADATA_DEFAULT: SnapshotMetadata =
    SnapshotMetadata { conf_state: None, index: 0, term: 0 };
static SNAPSHOT_DEFAULT: Snapshot = Snapshot { data: Vec::new(), metadata: None };

#[inline]
fn varint_size(v: u64) -> u32 {
    let mut n = 1u32;
    let mut v = v;
    while v >= 0x80 {
        v >>= 7;
        n += 1;
    }
    n
}

/// Size of a varint field with a 1-byte tag (field numbers 1..=15), or 0 if default.
#[inline]
fn u64_field(v: u64) -> u32 {
    if v == 0 { 0 } else { 1 + varint_size(v) }
}

#[inline]
fn bool_field(v: bool) -> u32 {
    if v { 2 } else { 0 }
}

#[inline]
fn bytes_field(b: &[u8]) -> u32 {
    if b.is_empty() { 0 } else { 1 + varint_size(b.len() as u64) + b.len() as u32 }
}

/// A length-delimited embedded message with a 1-byte tag.
#[inline]
fn msg_field(inner: u32) -> u32 {
    1 + varint_size(inner as u64) + inner
}

#[inline]
fn packed_u64s(v: &[u64]) -> u32 {
    if v.is_empty() {
        return 0;
    }
    let body: u32 = v.iter().map(|x| varint_size(*x)).sum();
    1 + varint_size(body as u64) + body
}

// ---------------------------------------------------------------------
// Enums (verified region: these are the types every verified module sees)
// ---------------------------------------------------------------------
verus! {


#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EntryType {
    EntryNormal = 0,
    EntryConfChange = 1,
    EntryConfChangeV2 = 2,
}
impl Default for EntryType {
    fn default() -> Self { EntryType::EntryNormal }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MessageType {
    MsgHup = 0,
    MsgBeat = 1,
    MsgPropose = 2,
    MsgAppend = 3,
    MsgAppendResponse = 4,
    MsgRequestVote = 5,
    MsgRequestVoteResponse = 6,
    MsgSnapshot = 7,
    MsgHeartbeat = 8,
    MsgHeartbeatResponse = 9,
    MsgUnreachable = 10,
    MsgSnapStatus = 11,
    MsgCheckQuorum = 12,
    MsgTransferLeader = 13,
    MsgTimeoutNow = 14,
    MsgReadIndex = 15,
    MsgReadIndexResp = 16,
    MsgRequestPreVote = 17,
    MsgRequestPreVoteResponse = 18,
}
impl Default for MessageType {
    fn default() -> Self { MessageType::MsgHup }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConfChangeTransition {
    Auto = 0,
    Implicit = 1,
    Explicit = 2,
}
impl Default for ConfChangeTransition {
    fn default() -> Self { ConfChangeTransition::Auto }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConfChangeType {
    AddNode = 0,
    RemoveNode = 1,
    AddLearnerNode = 2,
}
impl Default for ConfChangeType {
    fn default() -> Self { ConfChangeType::AddNode }
}

// ---------------------------------------------------------------------
// Messages
// ---------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct Entry {
    pub entry_type: EntryType,
    pub term: u64,
    pub index: u64,
    pub data: Vec<u8>,
    pub context: Vec<u8>,
    pub sync_log: bool,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for Entry {
    fn default() -> (out: Entry)
        ensures ({
            &&& out.entry_type == EntryType::EntryNormal
            &&& out.term == 0
            &&& out.index == 0
            &&& out.data@ == Seq::<u8>::empty()
            &&& out.context@ == Seq::<u8>::empty()
            &&& out.sync_log == false
        })
    {
        Entry { entry_type: EntryType::EntryNormal, term: 0, index: 0, data: Vec::new(), context: Vec::new(), sync_log: false }
    }
}

impl Entry {
    pub fn new_() -> Entry { Entry::default() }
    pub fn get_entry_type(&self) -> EntryType { self.entry_type }
    pub fn set_entry_type(&mut self, v: EntryType) { self.entry_type = v; }
    pub fn get_term(&self) -> u64 { self.term }
    pub fn set_term(&mut self, v: u64) { self.term = v; }
    pub fn get_index(&self) -> u64 { self.index }
    pub fn set_index(&mut self, v: u64) { self.index = v; }
    pub fn get_data(&self) -> &[u8] { &self.data }
    pub fn set_data(&mut self, v: Vec<u8>) { self.data = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_data(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).data, self.data@ == Seq::<u8>::empty(), *self == (Entry { data: self.data, ..*old(self) }),
    { std::mem::take(&mut self.data) }
    pub fn get_context(&self) -> &[u8] { &self.context }
    pub fn set_context(&mut self, v: Vec<u8>) { self.context = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_context(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).context, self.context@ == Seq::<u8>::empty(), *self == (Entry { context: self.context, ..*old(self) }),
    { std::mem::take(&mut self.context) }
    pub fn get_sync_log(&self) -> bool { self.sync_log }
    pub fn set_sync_log(&mut self, v: bool) { self.sync_log = v; }
    /// Exact protobuf3 wire size.
    #[verifier::external_body] // trusted arithmetic, see module doc
    pub fn compute_size(&self) -> u32 {
        u64_field(self.entry_type as u64)
            + u64_field(self.term)
            + u64_field(self.index)
            + bytes_field(&self.data)
            + bytes_field(&self.context)
            + bool_field(self.sync_log)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConfState {
    pub voters: Vec<u64>,
    pub learners: Vec<u64>,
    pub voters_outgoing: Vec<u64>,
    pub learners_next: Vec<u64>,
    pub auto_leave: bool,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for ConfState {
    fn default() -> (out: ConfState)
        ensures ({
            &&& out.voters@ == Seq::<u64>::empty()
            &&& out.learners@ == Seq::<u64>::empty()
            &&& out.voters_outgoing@ == Seq::<u64>::empty()
            &&& out.learners_next@ == Seq::<u64>::empty()
            &&& out.auto_leave == false
        })
    {
        ConfState { voters: Vec::new(), learners: Vec::new(), voters_outgoing: Vec::new(), learners_next: Vec::new(), auto_leave: false }
    }
}

impl ConfState {
    pub fn get_voters(&self) -> &[u64] { &self.voters }
    pub fn set_voters(&mut self, v: Vec<u64>) { self.voters = v; }
    pub fn mut_voters(&mut self) -> &mut Vec<u64> { &mut self.voters }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_voters(&mut self) -> (out: Vec<u64>)
        ensures out == old(self).voters, self.voters@ == Seq::<u64>::empty(), *self == (ConfState { voters: self.voters, ..*old(self) }),
    { std::mem::take(&mut self.voters) }
    pub fn get_learners(&self) -> &[u64] { &self.learners }
    pub fn set_learners(&mut self, v: Vec<u64>) { self.learners = v; }
    pub fn mut_learners(&mut self) -> &mut Vec<u64> { &mut self.learners }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_learners(&mut self) -> (out: Vec<u64>)
        ensures out == old(self).learners, self.learners@ == Seq::<u64>::empty(), *self == (ConfState { learners: self.learners, ..*old(self) }),
    { std::mem::take(&mut self.learners) }
    pub fn get_voters_outgoing(&self) -> &[u64] { &self.voters_outgoing }
    pub fn set_voters_outgoing(&mut self, v: Vec<u64>) { self.voters_outgoing = v; }
    pub fn mut_voters_outgoing(&mut self) -> &mut Vec<u64> { &mut self.voters_outgoing }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_voters_outgoing(&mut self) -> (out: Vec<u64>)
        ensures out == old(self).voters_outgoing, self.voters_outgoing@ == Seq::<u64>::empty(), *self == (ConfState { voters_outgoing: self.voters_outgoing, ..*old(self) }),
    { std::mem::take(&mut self.voters_outgoing) }
    pub fn get_learners_next(&self) -> &[u64] { &self.learners_next }
    pub fn set_learners_next(&mut self, v: Vec<u64>) { self.learners_next = v; }
    pub fn mut_learners_next(&mut self) -> &mut Vec<u64> { &mut self.learners_next }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_learners_next(&mut self) -> (out: Vec<u64>)
        ensures out == old(self).learners_next, self.learners_next@ == Seq::<u64>::empty(), *self == (ConfState { learners_next: self.learners_next, ..*old(self) }),
    { std::mem::take(&mut self.learners_next) }
    pub fn get_auto_leave(&self) -> bool { self.auto_leave }
    pub fn set_auto_leave(&mut self, v: bool) { self.auto_leave = v; }
    #[verifier::external_body] // trusted arithmetic, see module doc
    pub fn compute_size(&self) -> u32 {
        packed_u64s(&self.voters)
            + packed_u64s(&self.learners)
            + packed_u64s(&self.voters_outgoing)
            + packed_u64s(&self.learners_next)
            + bool_field(self.auto_leave)
    }
}

} // verus!

/// raft-proto `util`: build a ConfState from (voters, learners).
/// (outside verus!: generic IntoIterator extension is not in the subset)
impl<Iter1, Iter2> From<(Iter1, Iter2)> for ConfState
where
    Iter1: IntoIterator<Item = u64>,
    Iter2: IntoIterator<Item = u64>,
{
    fn from((voters, learners): (Iter1, Iter2)) -> Self {
        let mut conf_state = ConfState::default();
        conf_state.mut_voters().extend(voters);
        conf_state.mut_learners().extend(learners);
        conf_state
    }
}

verus! {

#[derive(Debug, Clone, PartialEq)]
pub struct SnapshotMetadata {
    pub conf_state: Option<ConfState>,
    pub index: u64,
    pub term: u64,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for SnapshotMetadata {
    fn default() -> (out: SnapshotMetadata)
        ensures ({
            &&& out.conf_state == None
            &&& out.index == 0
            &&& out.term == 0
        })
    {
        SnapshotMetadata { conf_state: None, index: 0, term: 0 }
    }
}

impl SnapshotMetadata {
    /// Generated-code semantics: an absent field reads as the proto default
    /// (a Vec value cannot be written in spec, so the default is stated
    /// through views).
    #[verifier::external_body]
    pub fn get_conf_state(&self) -> (out: &ConfState)
        ensures
            self.conf_state.is_some() ==> *out == self.conf_state.unwrap(),
            self.conf_state.is_none() ==> {
                &&& out.voters@ == Seq::<u64>::empty()
                &&& out.learners@ == Seq::<u64>::empty()
                &&& out.voters_outgoing@ == Seq::<u64>::empty()
                &&& out.learners_next@ == Seq::<u64>::empty()
                &&& out.auto_leave == false
            },
    {
        self.conf_state.as_ref().unwrap_or(&CONF_STATE_DEFAULT)
    }
    pub fn has_conf_state(&self) -> bool { self.conf_state.is_some() }
    pub fn set_conf_state(&mut self, v: ConfState) { self.conf_state = Some(v); }
    #[verifier::external_body] // Option::get_or_insert_with; the returned &mut is not modelled (gated paths only)
    pub fn mut_conf_state(&mut self) -> &mut ConfState {
        self.conf_state.get_or_insert_with(ConfState::default)
    }
    #[verifier::external_body] // Option::take + unwrap_or_default
    pub fn take_conf_state(&mut self) -> (out: ConfState)
        ensures old(self).conf_state.is_some() ==> out == old(self).conf_state.unwrap(), self.conf_state.is_none(), *self == (SnapshotMetadata { conf_state: None, ..*old(self) }),
    { self.conf_state.take().unwrap_or_default() }
    pub fn get_index(&self) -> u64 { self.index }
    pub fn set_index(&mut self, v: u64) { self.index = v; }
    pub fn get_term(&self) -> u64 { self.term }
    pub fn set_term(&mut self, v: u64) { self.term = v; }
    #[verifier::external_body] // trusted arithmetic, see module doc
    pub fn compute_size(&self) -> u32 {
        self.conf_state.as_ref().map_or(0, |c| msg_field(c.compute_size()))
            + u64_field(self.index)
            + u64_field(self.term)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Snapshot {
    pub data: Vec<u8>,
    pub metadata: Option<SnapshotMetadata>,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for Snapshot {
    fn default() -> (out: Snapshot)
        ensures ({
            &&& out.data@ == Seq::<u8>::empty()
            &&& out.metadata == None
        })
    {
        Snapshot { data: Vec::new(), metadata: None }
    }
}

impl Snapshot {
    /// The value `get_metadata` observes: the field, or the proto default.
    pub open spec fn spec_metadata(&self) -> SnapshotMetadata {
        match self.metadata {
            Some(m) => m,
            None => SnapshotMetadata { conf_state: None, index: 0, term: 0 },
        }
    }
    pub fn get_data(&self) -> &[u8] { &self.data }
    pub fn set_data(&mut self, v: Vec<u8>) { self.data = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_data(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).data, self.data@ == Seq::<u8>::empty(), *self == (Snapshot { data: self.data, ..*old(self) }),
    { std::mem::take(&mut self.data) }
    #[verifier::external_body]
    pub fn get_metadata(&self) -> (out: &SnapshotMetadata)
        ensures *out == self.spec_metadata(),
    {
        self.metadata.as_ref().unwrap_or(&SNAPSHOT_METADATA_DEFAULT)
    }
    pub fn has_metadata(&self) -> bool { self.metadata.is_some() }
    pub fn set_metadata(&mut self, v: SnapshotMetadata) { self.metadata = Some(v); }
    #[verifier::external_body] // Option::get_or_insert_with; the returned &mut is not modelled (gated paths only)
    pub fn mut_metadata(&mut self) -> &mut SnapshotMetadata {
        self.metadata.get_or_insert_with(SnapshotMetadata::default)
    }
    #[verifier::external_body] // Option::take + unwrap_or_default
    pub fn take_metadata(&mut self) -> (out: SnapshotMetadata)
        ensures old(self).metadata.is_some() ==> out == old(self).metadata.unwrap(), self.metadata.is_none(), *self == (Snapshot { metadata: None, ..*old(self) }),
    { self.metadata.take().unwrap_or_default() }
    /// raft-proto: a snapshot is empty iff its metadata index is 0.
    pub fn is_empty(&self) -> bool { self.get_metadata().index == 0 }
    #[verifier::external_body] // trusted arithmetic, see module doc
    pub fn compute_size(&self) -> u32 {
        bytes_field(&self.data)
            + self.metadata.as_ref().map_or(0, |m| msg_field(m.compute_size()))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Message {
    pub msg_type: MessageType,
    pub to: u64,
    pub from: u64,
    pub term: u64,
    pub log_term: u64,
    pub index: u64,
    pub entries: Vec<Entry>,
    pub commit: u64,
    pub commit_term: u64,
    pub snapshot: Option<Snapshot>,
    pub request_snapshot: u64,
    pub reject: bool,
    pub reject_hint: u64,
    pub context: Vec<u8>,
    pub deprecated_priority: u64,
    pub priority: i64,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for Message {
    fn default() -> (out: Message)
        ensures ({
            &&& out.msg_type == MessageType::MsgHup
            &&& out.to == 0
            &&& out.from == 0
            &&& out.term == 0
            &&& out.log_term == 0
            &&& out.index == 0
            &&& out.entries@ == Seq::<Entry>::empty()
            &&& out.commit == 0
            &&& out.commit_term == 0
            &&& out.snapshot == None
            &&& out.request_snapshot == 0
            &&& out.reject == false
            &&& out.reject_hint == 0
            &&& out.context@ == Seq::<u8>::empty()
            &&& out.deprecated_priority == 0
            &&& out.priority == 0
        })
    {
        Message { msg_type: MessageType::MsgHup, to: 0, from: 0, term: 0, log_term: 0, index: 0, entries: Vec::new(), commit: 0, commit_term: 0, snapshot: None, request_snapshot: 0, reject: false, reject_hint: 0, context: Vec::new(), deprecated_priority: 0, priority: 0 }
    }
}

impl Message {

    pub fn new_() -> Message { Message::default() }
    pub fn get_msg_type(&self) -> MessageType { self.msg_type }
    pub fn set_msg_type(&mut self, v: MessageType) { self.msg_type = v; }
    pub fn get_to(&self) -> u64 { self.to }
    pub fn set_to(&mut self, v: u64) { self.to = v; }
    pub fn get_from(&self) -> u64 { self.from }
    pub fn set_from(&mut self, v: u64) { self.from = v; }
    pub fn get_term(&self) -> u64 { self.term }
    pub fn set_term(&mut self, v: u64) { self.term = v; }
    pub fn get_log_term(&self) -> u64 { self.log_term }
    pub fn set_log_term(&mut self, v: u64) { self.log_term = v; }
    pub fn get_index(&self) -> u64 { self.index }
    pub fn set_index(&mut self, v: u64) { self.index = v; }
    pub fn get_entries(&self) -> &[Entry] { &self.entries }
    pub fn set_entries(&mut self, v: Vec<Entry>) { self.entries = v; }
    pub fn mut_entries(&mut self) -> &mut Vec<Entry> { &mut self.entries }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_entries(&mut self) -> (out: Vec<Entry>)
        ensures out == old(self).entries, self.entries@ == Seq::<Entry>::empty(), *self == (Message { entries: self.entries, ..*old(self) }),
    { std::mem::take(&mut self.entries) }
    pub fn get_commit(&self) -> u64 { self.commit }
    pub fn set_commit(&mut self, v: u64) { self.commit = v; }
    pub fn get_commit_term(&self) -> u64 { self.commit_term }
    pub fn set_commit_term(&mut self, v: u64) { self.commit_term = v; }
    #[verifier::external_body]
    pub fn get_snapshot(&self) -> (out: &Snapshot)
        ensures
            self.snapshot.is_some() ==> *out == self.snapshot.unwrap(),
            self.snapshot.is_none() ==> out.data@ == Seq::<u8>::empty() && out.metadata.is_none(),
    {
        self.snapshot.as_ref().unwrap_or(&SNAPSHOT_DEFAULT)
    }
    pub fn has_snapshot(&self) -> bool { self.snapshot.is_some() }
    pub fn set_snapshot(&mut self, v: Snapshot) { self.snapshot = Some(v); }
    #[verifier::external_body] // Option::get_or_insert_with; the returned &mut is not modelled (gated paths only)
    pub fn mut_snapshot(&mut self) -> &mut Snapshot {
        self.snapshot.get_or_insert_with(Snapshot::default)
    }
    #[verifier::external_body] // Option::take + unwrap_or_default
    pub fn take_snapshot(&mut self) -> (out: Snapshot)
        ensures old(self).snapshot.is_some() ==> out == old(self).snapshot.unwrap(), self.snapshot.is_none(), *self == (Message { snapshot: None, ..*old(self) }),
    { self.snapshot.take().unwrap_or_default() }
    pub fn get_request_snapshot(&self) -> u64 { self.request_snapshot }
    pub fn set_request_snapshot(&mut self, v: u64) { self.request_snapshot = v; }
    pub fn get_reject(&self) -> bool { self.reject }
    pub fn set_reject(&mut self, v: bool) { self.reject = v; }
    pub fn get_reject_hint(&self) -> u64 { self.reject_hint }
    pub fn set_reject_hint(&mut self, v: u64) { self.reject_hint = v; }
    pub fn get_context(&self) -> &[u8] { &self.context }
    pub fn set_context(&mut self, v: Vec<u8>) { self.context = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_context(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).context, self.context@ == Seq::<u8>::empty(), *self == (Message { context: self.context, ..*old(self) }),
    { std::mem::take(&mut self.context) }
    pub fn get_priority(&self) -> i64 { self.priority }
    pub fn set_priority(&mut self, v: i64) { self.priority = v; }
    /// Exact protobuf3 wire size (field 16 `priority` carries a 2-byte tag).
    #[verifier::external_body] // trusted arithmetic, see module doc
    pub fn compute_size(&self) -> u32 {
        let mut s = u64_field(self.msg_type as u64)
            + u64_field(self.to)
            + u64_field(self.from)
            + u64_field(self.term)
            + u64_field(self.log_term)
            + u64_field(self.index)
            + u64_field(self.commit)
            + u64_field(self.commit_term)
            + u64_field(self.request_snapshot)
            + bool_field(self.reject)
            + u64_field(self.reject_hint)
            + bytes_field(&self.context)
            + u64_field(self.deprecated_priority);
        for e in &self.entries {
            s += msg_field(e.compute_size());
        }
        if let Some(snap) = &self.snapshot {
            s += msg_field(snap.compute_size());
        }
        if self.priority != 0 {
            s += 2 + varint_size(self.priority as u64);
        }
        s
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HardState {
    pub term: u64,
    pub vote: u64,
    pub commit: u64,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for HardState {
    fn default() -> (out: HardState)
        ensures ({
            &&& out.term == 0
            &&& out.vote == 0
            &&& out.commit == 0
        })
    {
        HardState { term: 0, vote: 0, commit: 0 }
    }
}

impl HardState {
    pub fn get_term(&self) -> u64 { self.term }
    pub fn set_term(&mut self, v: u64) { self.term = v; }
    pub fn get_vote(&self) -> u64 { self.vote }
    pub fn set_vote(&mut self, v: u64) { self.vote = v; }
    pub fn get_commit(&self) -> u64 { self.commit }
    pub fn set_commit(&mut self, v: u64) { self.commit = v; }
}

// ---------------------------------------------------------------------
// Membership change payloads (gated path, audit §3.2)
// ---------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct ConfChange {
    pub change_type: ConfChangeType,
    pub node_id: u64,
    pub context: Vec<u8>,
    pub id: u64,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for ConfChange {
    fn default() -> (out: ConfChange)
        ensures ({
            &&& out.change_type == ConfChangeType::AddNode
            &&& out.node_id == 0
            &&& out.context@ == Seq::<u8>::empty()
            &&& out.id == 0
        })
    {
        ConfChange { change_type: ConfChangeType::AddNode, node_id: 0, context: Vec::new(), id: 0 }
    }
}

impl ConfChange {
    pub fn get_change_type(&self) -> ConfChangeType { self.change_type }
    pub fn set_change_type(&mut self, v: ConfChangeType) { self.change_type = v; }
    pub fn get_node_id(&self) -> u64 { self.node_id }
    pub fn set_node_id(&mut self, v: u64) { self.node_id = v; }
    pub fn get_context(&self) -> &[u8] { &self.context }
    pub fn set_context(&mut self, v: Vec<u8>) { self.context = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_context(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).context, self.context@ == Seq::<u8>::empty(), *self == (ConfChange { context: self.context, ..*old(self) }),
    { std::mem::take(&mut self.context) }
    pub fn get_id(&self) -> u64 { self.id }
    pub fn set_id(&mut self, v: u64) { self.id = v; }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConfChangeSingle {
    pub change_type: ConfChangeType,
    pub node_id: u64,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for ConfChangeSingle {
    fn default() -> (out: ConfChangeSingle)
        ensures ({
            &&& out.change_type == ConfChangeType::AddNode
            &&& out.node_id == 0
        })
    {
        ConfChangeSingle { change_type: ConfChangeType::AddNode, node_id: 0 }
    }
}

impl ConfChangeSingle {
    pub fn get_change_type(&self) -> ConfChangeType { self.change_type }
    pub fn set_change_type(&mut self, v: ConfChangeType) { self.change_type = v; }
    pub fn get_node_id(&self) -> u64 { self.node_id }
    pub fn set_node_id(&mut self, v: u64) { self.node_id = v; }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConfChangeV2 {
    pub transition: ConfChangeTransition,
    pub changes: Vec<ConfChangeSingle>,
    pub context: Vec<u8>,
}

/// proto3 default (hand-written: derived `Default` is external to Verus).
impl Default for ConfChangeV2 {
    fn default() -> (out: ConfChangeV2)
        ensures ({
            &&& out.transition == ConfChangeTransition::Auto
            &&& out.changes@ == Seq::<ConfChangeSingle>::empty()
            &&& out.context@ == Seq::<u8>::empty()
        })
    {
        ConfChangeV2 { transition: ConfChangeTransition::Auto, changes: Vec::new(), context: Vec::new() }
    }
}

impl ConfChangeV2 {
    pub fn get_transition(&self) -> ConfChangeTransition { self.transition }
    pub fn set_transition(&mut self, v: ConfChangeTransition) { self.transition = v; }
    pub fn get_changes(&self) -> &[ConfChangeSingle] { &self.changes }
    pub fn set_changes(&mut self, v: Vec<ConfChangeSingle>) { self.changes = v; }
    pub fn mut_changes(&mut self) -> &mut Vec<ConfChangeSingle> { &mut self.changes }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_changes(&mut self) -> (out: Vec<ConfChangeSingle>)
        ensures out == old(self).changes, self.changes@ == Seq::<ConfChangeSingle>::empty(), *self == (ConfChangeV2 { changes: self.changes, ..*old(self) }),
    { std::mem::take(&mut self.changes) }
    pub fn get_context(&self) -> &[u8] { &self.context }
    pub fn set_context(&mut self, v: Vec<u8>) { self.context = v; }
    #[verifier::external_body] // core::mem::take is outside the Verus subset
    pub fn take_context(&mut self) -> (out: Vec<u8>)
        ensures out == old(self).context, self.context@ == Seq::<u8>::empty(), *self == (ConfChangeV2 { context: self.context, ..*old(self) }),
    { std::mem::take(&mut self.context) }

    // raft-proto `confchange.rs`
    pub fn enter_joint(&self) -> Option<bool> {
        if self.get_transition() != ConfChangeTransition::Auto || self.changes.len() > 1 {
            match self.get_transition() {
                ConfChangeTransition::Auto | ConfChangeTransition::Implicit => Some(true),
                ConfChangeTransition::Explicit => Some(false),
            }
        } else {
            None
        }
    }
    pub fn leave_joint(&self) -> bool {
        self.get_transition() == ConfChangeTransition::Auto && self.changes.is_empty()
    }
}

} // verus!

/// raft-proto `confchange.rs`
pub fn new_conf_change_single(node_id: u64, ty: ConfChangeType) -> ConfChangeSingle {
    let mut single = ConfChangeSingle::default();
    single.node_id = node_id;
    single.set_change_type(ty);
    single
}

/// raft-proto `confchange.rs`
pub trait ConfChangeI {
    fn into_v2(self) -> ConfChangeV2;
    fn as_v2(&self) -> Cow<'_, ConfChangeV2>;
    fn as_v1(&self) -> Option<&ConfChange>;
}

impl ConfChangeI for ConfChange {
    #[inline]
    fn into_v2(mut self) -> ConfChangeV2 {
        let mut cc = ConfChangeV2::default();
        let single = new_conf_change_single(self.node_id, self.get_change_type());
        cc.mut_changes().push(single);
        cc.set_context(self.take_context());
        cc
    }
    #[inline]
    fn as_v2(&self) -> Cow<'_, ConfChangeV2> { Cow::Owned(self.clone().into_v2()) }
    #[inline]
    fn as_v1(&self) -> Option<&ConfChange> { Some(self) }
}

impl ConfChangeI for ConfChangeV2 {
    #[inline]
    fn into_v2(self) -> ConfChangeV2 { self }
    #[inline]
    fn as_v2(&self) -> Cow<'_, ConfChangeV2> { Cow::Borrowed(self) }
    #[inline]
    fn as_v1(&self) -> Option<&ConfChange> { None }
}

/// raft-proto `confstate.rs`
fn eq_without_order(lhs: &[u64], rhs: &[u64]) -> bool {
    for l in lhs {
        if !rhs.contains(l) {
            return false;
        }
    }
    for r in rhs {
        if !lhs.contains(r) {
            return false;
        }
    }
    true
}

/// raft-proto `confstate.rs`
#[must_use]
pub fn conf_state_eq(lhs: &ConfState, rhs: &ConfState) -> bool {
    if lhs.get_voters() == rhs.get_voters()
        && lhs.get_learners() == rhs.get_learners()
        && lhs.get_voters_outgoing() == rhs.get_voters_outgoing()
        && lhs.get_learners_next() == rhs.get_learners_next()
        && lhs.auto_leave == rhs.auto_leave
    {
        return true;
    }
    eq_without_order(lhs.get_voters(), rhs.get_voters())
        && eq_without_order(lhs.get_learners(), rhs.get_learners())
        && eq_without_order(lhs.get_voters_outgoing(), rhs.get_voters_outgoing())
        && eq_without_order(lhs.get_learners_next(), rhs.get_learners_next())
        && lhs.auto_leave == rhs.auto_leave
}

// ---------------------------------------------------------------------
// protocompat: the codec surface raft-rs touches (gated path only).
// ---------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PbError(pub String);

impl std::fmt::Display for PbError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{}", self.0) }
}

fn put_u64(out: &mut Vec<u8>, v: u64) { out.extend_from_slice(&v.to_le_bytes()); }
fn get_u64(b: &[u8], at: &mut usize) -> Result<u64, PbError> {
    if b.len() < *at + 8 {
        return Err(PbError("truncated".to_string()));
    }
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[*at..*at + 8]);
    *at += 8;
    Ok(u64::from_le_bytes(a))
}

verus! {

/// The one method of the protobuf `Message` trait that raft-rs's
/// non-gated code relies on (`util::limit_size`).
pub trait PbMessage {
    fn compute_size(&self) -> u32;
}

impl PbMessage for Entry {
    fn compute_size(&self) -> u32 { Entry::compute_size(self) }
}
impl PbMessage for Message {
    fn compute_size(&self) -> u32 { Message::compute_size(self) }
}
impl PbMessage for Snapshot {
    fn compute_size(&self) -> u32 { Snapshot::compute_size(self) }
}
impl PbMessage for SnapshotMetadata {
    fn compute_size(&self) -> u32 { SnapshotMetadata::compute_size(self) }
}
impl PbMessage for ConfState {
    fn compute_size(&self) -> u32 { ConfState::compute_size(self) }
}

} // verus!

/// Fixed-layout codec for the gated membership-change payloads.
pub trait PbMessageExt: Sized {
    fn compute_size(&self) -> u32;
    fn merge_from_bytes(&mut self, bytes: &[u8]) -> Result<(), PbError>;
    fn write_to_bytes(&self) -> Result<Vec<u8>, PbError>;
}

impl PbMessageExt for ConfChange {
    fn compute_size(&self) -> u32 {
        u64_field(self.change_type as u64) + u64_field(self.node_id)
            + bytes_field(&self.context) + u64_field(self.id)
    }
    fn write_to_bytes(&self) -> Result<Vec<u8>, PbError> {
        let mut out = Vec::new();
        put_u64(&mut out, self.change_type as u64);
        put_u64(&mut out, self.node_id);
        put_u64(&mut out, self.id);
        put_u64(&mut out, self.context.len() as u64);
        out.extend_from_slice(&self.context);
        Ok(out)
    }
    fn merge_from_bytes(&mut self, b: &[u8]) -> Result<(), PbError> {
        let mut at = 0;
        self.change_type = match get_u64(b, &mut at)? {
            0 => ConfChangeType::AddNode,
            1 => ConfChangeType::RemoveNode,
            2 => ConfChangeType::AddLearnerNode,
            _ => return Err(PbError("bad change_type".to_string())),
        };
        self.node_id = get_u64(b, &mut at)?;
        self.id = get_u64(b, &mut at)?;
        let n = get_u64(b, &mut at)? as usize;
        if b.len() < at + n {
            return Err(PbError("truncated".to_string()));
        }
        self.context = b[at..at + n].to_vec();
        Ok(())
    }
}

impl PbMessageExt for ConfChangeV2 {
    fn compute_size(&self) -> u32 {
        let mut s = u64_field(self.transition as u64) + bytes_field(&self.context);
        for c in &self.changes {
            s += msg_field(u64_field(c.change_type as u64) + u64_field(c.node_id));
        }
        s
    }
    fn write_to_bytes(&self) -> Result<Vec<u8>, PbError> {
        let mut out = Vec::new();
        put_u64(&mut out, self.transition as u64);
        put_u64(&mut out, self.changes.len() as u64);
        for c in &self.changes {
            put_u64(&mut out, c.change_type as u64);
            put_u64(&mut out, c.node_id);
        }
        put_u64(&mut out, self.context.len() as u64);
        out.extend_from_slice(&self.context);
        Ok(out)
    }
    fn merge_from_bytes(&mut self, b: &[u8]) -> Result<(), PbError> {
        let mut at = 0;
        self.transition = match get_u64(b, &mut at)? {
            0 => ConfChangeTransition::Auto,
            1 => ConfChangeTransition::Implicit,
            2 => ConfChangeTransition::Explicit,
            _ => return Err(PbError("bad transition".to_string())),
        };
        let n = get_u64(b, &mut at)? as usize;
        self.changes.clear();
        for _ in 0..n {
            let ty = match get_u64(b, &mut at)? {
                0 => ConfChangeType::AddNode,
                1 => ConfChangeType::RemoveNode,
                2 => ConfChangeType::AddLearnerNode,
                _ => return Err(PbError("bad change_type".to_string())),
            };
            let id = get_u64(b, &mut at)?;
            self.changes.push(new_conf_change_single(id, ty));
        }
        let m = get_u64(b, &mut at)? as usize;
        if b.len() < at + m {
            return Err(PbError("truncated".to_string()));
        }
        self.context = b[at..at + m].to_vec();
        Ok(())
    }
}
