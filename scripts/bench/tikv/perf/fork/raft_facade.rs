// [TiKV perf fork, B3] raft-rs's API over raft-proto's types, in front of the verified port (docs/ghost-log/tikv/
// b2-survey.md §4 (a), perf.md §4). Mounted by make_raft.py as `crate::facade` and re-exported at the crate root, so
// TiKV's `raft::..` paths resolve here. Trusted glue, like B1's scheduler glue: it converts and delegates, and
// decides nothing.
//
// - The port is unchanged (`crate::ports::raftrs`); it keeps its own message types (`port::eraftpb`: plain structs,
//   `Arc<Vec<u8>>` payloads). TiKV's wire and disk formats are raft-proto's, so every message, entry, hard state,
//   conf state and snapshot is converted where it crosses (`conv`). Port to raft-proto shares a payload
//   (`Bytes::from_owner`); raft-proto to port takes the buffer when the `Bytes` owns it alone, else copies it.
// - The port encodes a `ConfChange` in its own layout (port eraftpb.rs, `PbMessageExt`); TiKV decodes conf-change
//   entries with protobuf. A conf-change entry is re-encoded when it crosses, so the port's log holds the port's
//   layout and TiKV's holds protobuf's.
// - `RawNode` derefs to the port's `RawNode`: TiKV's reads and writes of raft's state through `raft_group.raft`
//   (about 290 sites, b2-survey.md §2.3) reach the port's fields unchanged. Every `RawNode` method TiKV calls is
//   defined here with raft-rs's signature (an inherent method wins over the deref).
// - `Storage` is raft-rs's trait over raft-proto's types; `PortStore` presents a TiKV store to the port.
// - `Error` / `StorageError` are raft-rs's (the port carries strings; raft-rs a boxed error and protobuf's).

use std::borrow::Cow;
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

use crate::ports::raftrs as port;
use port::protocompat::PbMessageExt as _;
use protobuf::{Message as _, ProtobufEnum, RepeatedField, SingularPtrField};
pub use raft_proto::eraftpb;
use raft_proto::eraftpb as pb;
pub use raft_proto::protocompat;
use raft_proto::ConfChangeI;
use vstd::prelude::Ghost;

// ---- the port's types that carry no message type: raft-rs's, as they are ----
pub use port::{
    majority, Changer as PortChanger, Config, Inflights, JointConfig, MajorityConfig, MapChange, Peer, Progress,
    ProgressState, ProgressTracker, Raft, RaftLog, ReadOnlyOption, ReadState, SnapshotStatus, SoftState, StateRole,
    Unstable, CAMPAIGN_ELECTION, CAMPAIGN_PRE_ELECTION, CAMPAIGN_TRANSFER, INVALID_ID, INVALID_INDEX, NO_LIMIT,
};
pub use port::storage::GetEntriesContext;

pub type DefaultHashBuilder = port::DefaultHashBuilder;
pub type HashMap<K, V> = port::HashMap<K, V>;
pub type HashSet<K> = port::HashSet<K>;

pub mod prelude {
    pub use raft_proto::prelude::*;

    pub use super::{Config, Peer, Progress, RaftState, RawNode, ReadOnlyOption, ReadState, Ready, SnapshotStatus,
                    Status, Storage};
    pub use crate::ports::raftrs::Raft;
}

pub mod raw_node {
    pub use super::{is_empty_snap, LightReady, Peer, RawNode, Ready, SnapshotStatus};
}

pub mod storage {
    pub use super::{GetEntriesContext, RaftState, Storage};
}

// ---- errors: raft-rs's (src/errors.rs at the pin) ----

/// The base error type for raft
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// An IO error occurred
    #[error("{0}")]
    Io(#[from] std::io::Error),
    /// A storage error occurred.
    #[error("{0}")]
    Store(#[from] StorageError),
    /// Raft cannot step the local message.
    #[error("raft: cannot step raft local message")]
    StepLocalMsg,
    /// The raft peer is not found and thus cannot step.
    #[error("raft: cannot step as peer not found")]
    StepPeerNotFound,
    /// The proposal of changes was dropped.
    #[error("raft: proposal dropped")]
    ProposalDropped,
    /// The configuration is invalid.
    #[error("{0}")]
    ConfigInvalid(String),
    /// A protobuf message codec failed in some manner.
    #[error("protobuf codec error {0:?}")]
    CodecError(#[from] protobuf::ProtobufError),
    /// The node exists, but should not.
    #[error("The node {id} already exists in the {set} set.")]
    Exists { id: u64, set: &'static str },
    /// The node does not exist, but should.
    #[error("The node {id} is not in the {set} set.")]
    NotExists { id: u64, set: &'static str },
    /// ConfChange proposal is invalid.
    #[error("{0}")]
    ConfChangeError(String),
    /// The request snapshot is dropped.
    #[error("raft: request snapshot dropped")]
    RequestSnapshotDropped,
}

impl PartialEq for Error {
    #[allow(clippy::match_like_matches_macro)]
    fn eq(&self, other: &Error) -> bool {
        match (self, other) {
            (Error::StepPeerNotFound, Error::StepPeerNotFound) => true,
            (Error::ProposalDropped, Error::ProposalDropped) => true,
            (Error::Store(ref e1), Error::Store(ref e2)) => e1 == e2,
            (Error::Io(ref e1), Error::Io(ref e2)) => e1.kind() == e2.kind(),
            (Error::StepLocalMsg, Error::StepLocalMsg) => true,
            (Error::ConfigInvalid(ref e1), Error::ConfigInvalid(ref e2)) => e1 == e2,
            (Error::RequestSnapshotDropped, Error::RequestSnapshotDropped) => true,
            (Error::ConfChangeError(e1), Error::ConfChangeError(e2)) => e1 == e2,
            _ => false,
        }
    }
}

/// An error with the storage.
#[derive(Debug, thiserror::Error)]
pub enum StorageError {
    /// The storage was compacted and not accessible
    #[error("log compacted")]
    Compacted,
    /// The log is not available.
    #[error("log unavailable")]
    Unavailable,
    /// The log is being fetched.
    #[error("log is temporarily unavailable")]
    LogTemporarilyUnavailable,
    /// The snapshot is out of date.
    #[error("snapshot out of date")]
    SnapshotOutOfDate,
    /// The snapshot is being created.
    #[error("snapshot is temporarily unavailable")]
    SnapshotTemporarilyUnavailable,
    /// Some other error occurred.
    #[error("unknown error {0}")]
    Other(#[from] Box<dyn std::error::Error + Sync + Send>),
}

impl PartialEq for StorageError {
    #[allow(clippy::match_like_matches_macro)]
    fn eq(&self, other: &StorageError) -> bool {
        match (self, other) {
            (StorageError::Compacted, StorageError::Compacted) => true,
            (StorageError::Unavailable, StorageError::Unavailable) => true,
            (StorageError::LogTemporarilyUnavailable, StorageError::LogTemporarilyUnavailable) => true,
            (StorageError::SnapshotOutOfDate, StorageError::SnapshotOutOfDate) => true,
            (StorageError::SnapshotTemporarilyUnavailable, StorageError::SnapshotTemporarilyUnavailable) => true,
            _ => false,
        }
    }
}

/// A result type that wraps up the raft errors.
pub type Result<T> = std::result::Result<T, Error>;

// ---- conversions ----

/// The conversions between raft-proto's types and the port's (public: the fork's TiKV patches use them where TiKV
/// hands raft-proto values to the port's state directly).
pub mod conv {
    use super::*;
    use port::eraftpb as pe;

    struct ArcVec(Arc<Vec<u8>>);
    impl AsRef<[u8]> for ArcVec {
        fn as_ref(&self) -> &[u8] {
            self.0.as_slice()
        }
    }

    /// The port's payload as raft-proto's, sharing the buffer.
    pub fn bytes_to_pb(b: &pe::Bytes) -> bytes::Bytes {
        if b.is_empty() {
            bytes::Bytes::new()
        } else {
            bytes::Bytes::from_owner(ArcVec(b.clone()))
        }
    }

    /// raft-proto's payload as the port's: the buffer itself when the `Bytes` owns it alone, else a copy.
    pub fn bytes_from_pb(b: bytes::Bytes) -> pe::Bytes {
        if b.is_empty() {
            pe::empty_bytes()
        } else {
            Arc::new(Vec::<u8>::from(b))
        }
    }

    macro_rules! enum_conv {
        ($to_pb:ident, $from_pb:ident, $t:ident, [$($v:ident),*]) => {
            pub fn $to_pb(x: pe::$t) -> pb::$t {
                match x { $(pe::$t::$v => pb::$t::$v),* }
            }
            pub fn $from_pb(x: pb::$t) -> pe::$t {
                match x { $(pb::$t::$v => pe::$t::$v),* }
            }
        };
    }
    enum_conv!(entry_type_to_pb, entry_type_from_pb, EntryType, [EntryNormal, EntryConfChange, EntryConfChangeV2]);
    enum_conv!(msg_type_to_pb, msg_type_from_pb, MessageType, [
        MsgHup, MsgBeat, MsgPropose, MsgAppend, MsgAppendResponse, MsgRequestVote, MsgRequestVoteResponse, MsgSnapshot,
        MsgHeartbeat, MsgHeartbeatResponse, MsgUnreachable, MsgSnapStatus, MsgCheckQuorum, MsgTransferLeader,
        MsgTimeoutNow, MsgReadIndex, MsgReadIndexResp, MsgRequestPreVote, MsgRequestPreVoteResponse]);
    enum_conv!(cc_type_to_pb, cc_type_from_pb, ConfChangeType, [AddNode, RemoveNode, AddLearnerNode]);
    enum_conv!(cc_transition_to_pb, cc_transition_from_pb, ConfChangeTransition, [Auto, Implicit, Explicit]);

    pub fn hs_to_pb(h: &pe::HardState) -> pb::HardState {
        let mut o = pb::HardState::default();
        o.term = h.term;
        o.vote = h.vote;
        o.commit = h.commit;
        o
    }

    pub fn hs_from_pb(h: &pb::HardState) -> pe::HardState {
        pe::HardState { term: h.term, vote: h.vote, commit: h.commit }
    }

    pub fn cs_to_pb(c: &pe::ConfState) -> pb::ConfState {
        let mut o = pb::ConfState::default();
        o.voters = c.voters.clone();
        o.learners = c.learners.clone();
        o.voters_outgoing = c.voters_outgoing.clone();
        o.learners_next = c.learners_next.clone();
        o.auto_leave = c.auto_leave;
        o
    }

    pub fn cs_from_pb(c: &pb::ConfState) -> pe::ConfState {
        pe::ConfState {
            voters: c.voters.clone(),
            learners: c.learners.clone(),
            voters_outgoing: c.voters_outgoing.clone(),
            learners_next: c.learners_next.clone(),
            auto_leave: c.auto_leave,
        }
    }

    pub fn ccs_to_pb(c: &pe::ConfChangeSingle) -> pb::ConfChangeSingle {
        let mut o = pb::ConfChangeSingle::default();
        o.change_type = cc_type_to_pb(c.change_type);
        o.node_id = c.node_id;
        o
    }

    pub fn ccs_from_pb(c: &pb::ConfChangeSingle) -> pe::ConfChangeSingle {
        pe::ConfChangeSingle { change_type: cc_type_from_pb(c.change_type), node_id: c.node_id }
    }

    pub fn cc_to_pb(c: &pe::ConfChange) -> pb::ConfChange {
        let mut o = pb::ConfChange::default();
        o.change_type = cc_type_to_pb(c.change_type);
        o.node_id = c.node_id;
        o.context = bytes::Bytes::from(c.context.clone());
        o.id = c.id;
        o
    }

    pub fn cc_from_pb(c: &pb::ConfChange) -> pe::ConfChange {
        pe::ConfChange { change_type: cc_type_from_pb(c.change_type), node_id: c.node_id, context: c.context.to_vec(), id: c.id }
    }

    pub fn cc2_to_pb(c: &pe::ConfChangeV2) -> pb::ConfChangeV2 {
        let mut o = pb::ConfChangeV2::default();
        o.transition = cc_transition_to_pb(c.transition);
        o.changes = RepeatedField::from_vec(c.changes.iter().map(ccs_to_pb).collect());
        o.context = bytes::Bytes::from(c.context.clone());
        o
    }

    pub fn cc2_from_pb(c: &pb::ConfChangeV2) -> pe::ConfChangeV2 {
        pe::ConfChangeV2 {
            transition: cc_transition_from_pb(c.transition),
            changes: c.changes.iter().map(ccs_from_pb).collect(),
            context: c.context.to_vec(),
        }
    }

    /// An entry's payload as the other side encodes it: a conf change is re-encoded (port layout <-> protobuf);
    /// anything else, or a payload that does not parse, passes as it is.
    fn data_to_pb(t: pe::EntryType, d: &pe::Bytes) -> bytes::Bytes {
        let re = match t {
            pe::EntryType::EntryConfChange if !d.is_empty() =>
                pe::parse_conf_change_v1(d.as_slice()).and_then(|cc| cc_to_pb(&cc).write_to_bytes().ok()),
            pe::EntryType::EntryConfChangeV2 if !d.is_empty() =>
                pe::parse_conf_change_v2(d.as_slice()).and_then(|cc| cc2_to_pb(&cc).write_to_bytes().ok()),
            _ => None,
        };
        match re {
            Some(v) => bytes::Bytes::from(v),
            None => bytes_to_pb(d),
        }
    }

    fn data_from_pb(t: pb::EntryType, d: bytes::Bytes) -> pe::Bytes {
        let re = match t {
            pb::EntryType::EntryConfChange if !d.is_empty() => {
                let mut cc = pb::ConfChange::default();
                cc.merge_from_bytes(&d).ok().and_then(|_| cc_from_pb(&cc).write_to_bytes().ok())
            }
            pb::EntryType::EntryConfChangeV2 if !d.is_empty() => {
                let mut cc = pb::ConfChangeV2::default();
                cc.merge_from_bytes(&d).ok().and_then(|_| cc2_from_pb(&cc).write_to_bytes().ok())
            }
            _ => None,
        };
        match re {
            Some(v) => Arc::new(v),
            None => bytes_from_pb(d),
        }
    }

    pub fn entry_to_pb(e: &pe::Entry) -> pb::Entry {
        let mut o = pb::Entry::default();
        o.entry_type = entry_type_to_pb(e.entry_type);
        o.term = e.term;
        o.index = e.index;
        o.data = data_to_pb(e.entry_type, &e.data);
        o.context = bytes_to_pb(&e.context);
        o.sync_log = e.sync_log;
        o
    }

    pub fn entry_from_pb(e: pb::Entry) -> pe::Entry {
        let t = e.entry_type;
        pe::Entry {
            entry_type: entry_type_from_pb(t),
            term: e.term,
            index: e.index,
            data: data_from_pb(t, e.data),
            context: bytes_from_pb(e.context),
            sync_log: e.sync_log,
        }
    }

    pub fn entries_to_pb(es: Vec<pe::Entry>) -> Vec<pb::Entry> {
        es.iter().map(entry_to_pb).collect()
    }

    pub fn entries_from_pb(es: Vec<pb::Entry>) -> Vec<pe::Entry> {
        es.into_iter().map(entry_from_pb).collect()
    }

    pub fn meta_to_pb(m: &pe::SnapshotMetadata) -> pb::SnapshotMetadata {
        let mut o = pb::SnapshotMetadata::default();
        o.conf_state = match &m.conf_state {
            Some(c) => SingularPtrField::some(cs_to_pb(c)),
            None => SingularPtrField::none(),
        };
        o.index = m.index;
        o.term = m.term;
        o
    }

    pub fn meta_from_pb(m: &pb::SnapshotMetadata) -> pe::SnapshotMetadata {
        pe::SnapshotMetadata { conf_state: m.conf_state.as_ref().map(cs_from_pb), index: m.index, term: m.term }
    }

    pub fn snap_to_pb(s: &pe::Snapshot) -> pb::Snapshot {
        let mut o = pb::Snapshot::default();
        o.data = bytes_to_pb(&s.data);
        o.metadata = match &s.metadata {
            Some(m) => SingularPtrField::some(meta_to_pb(m)),
            None => SingularPtrField::none(),
        };
        o
    }

    /// The prefix a snapshot stands for is ghost (erased here): `assume_new`, as every plain caller of the port.
    pub fn snap_from_pb(mut s: pb::Snapshot) -> pe::Snapshot {
        let metadata = s.metadata.take().map(|m| meta_from_pb(&m));
        pe::Snapshot { data: bytes_from_pb(std::mem::take(&mut s.data)), metadata, prefix: Ghost::assume_new() }
    }

    pub fn msg_to_pb(m: &pe::Message) -> pb::Message {
        let mut o = pb::Message::default();
        o.msg_type = msg_type_to_pb(m.msg_type);
        o.to = m.to;
        o.from = m.from;
        o.term = m.term;
        o.log_term = m.log_term;
        o.index = m.index;
        o.entries = RepeatedField::from_vec(m.entries.iter().map(entry_to_pb).collect());
        o.commit = m.commit;
        o.commit_term = m.commit_term;
        o.snapshot = match &m.snapshot {
            Some(s) => SingularPtrField::some(snap_to_pb(s)),
            None => SingularPtrField::none(),
        };
        o.request_snapshot = m.request_snapshot;
        o.reject = m.reject;
        o.reject_hint = m.reject_hint;
        o.context = bytes_to_pb(&m.context);
        o.deprecated_priority = m.deprecated_priority;
        o.priority = m.priority;
        o
    }

    pub fn msgs_to_pb(ms: Vec<pe::Message>) -> Vec<pb::Message> {
        ms.iter().map(msg_to_pb).collect()
    }

    pub fn msg_from_pb(mut m: pb::Message) -> pe::Message {
        let snapshot = m.snapshot.take().map(snap_from_pb);
        let entries = m.entries.into_vec().into_iter().map(entry_from_pb).collect();
        pe::Message {
            msg_type: msg_type_from_pb(m.msg_type),
            to: m.to,
            from: m.from,
            term: m.term,
            log_term: m.log_term,
            index: m.index,
            entries,
            commit: m.commit,
            commit_term: m.commit_term,
            snapshot,
            request_snapshot: m.request_snapshot,
            reject: m.reject,
            reject_hint: m.reject_hint,
            context: bytes_from_pb(m.context),
            deprecated_priority: m.deprecated_priority,
            priority: m.priority,
        }
    }

    pub fn storage_err_to_port(e: StorageError) -> port::StorageError {
        match e {
            StorageError::Compacted => port::StorageError::Compacted,
            StorageError::Unavailable => port::StorageError::Unavailable,
            StorageError::LogTemporarilyUnavailable => port::StorageError::LogTemporarilyUnavailable,
            StorageError::SnapshotOutOfDate => port::StorageError::SnapshotOutOfDate,
            StorageError::SnapshotTemporarilyUnavailable => port::StorageError::SnapshotTemporarilyUnavailable,
            StorageError::Other(b) => port::StorageError::Other(b.to_string()),
        }
    }

    pub fn storage_err_from_port(e: port::StorageError) -> StorageError {
        match e {
            port::StorageError::Compacted => StorageError::Compacted,
            port::StorageError::Unavailable => StorageError::Unavailable,
            port::StorageError::LogTemporarilyUnavailable => StorageError::LogTemporarilyUnavailable,
            port::StorageError::SnapshotOutOfDate => StorageError::SnapshotOutOfDate,
            port::StorageError::SnapshotTemporarilyUnavailable => StorageError::SnapshotTemporarilyUnavailable,
            port::StorageError::Other(s) => StorageError::Other(s.into()),
        }
    }

    pub fn err_to_port(e: Error) -> port::Error {
        match e {
            Error::Store(se) => port::Error::Store(storage_err_to_port(se)),
            Error::Io(e) => port::Error::Io(e.to_string()),
            Error::StepLocalMsg => port::Error::StepLocalMsg,
            Error::StepPeerNotFound => port::Error::StepPeerNotFound,
            Error::ProposalDropped => port::Error::ProposalDropped,
            Error::ConfigInvalid(s) => port::Error::ConfigInvalid(s),
            Error::CodecError(e) => port::Error::ConfigInvalid(format!("codec: {:?}", e)),
            Error::Exists { id, set } => port::Error::Exists { id, set },
            Error::NotExists { id, set } => port::Error::NotExists { id, set },
            Error::ConfChangeError(s) => port::Error::ConfChangeError(s),
            Error::RequestSnapshotDropped => port::Error::RequestSnapshotDropped,
        }
    }

    /// The port's own refusals (its gated entry points; the facade calls the ungated ones) read as raft-rs's
    /// `ConfigInvalid`.
    pub fn err_from_port(e: port::Error) -> Error {
        match e {
            port::Error::Io(s) => Error::Io(std::io::Error::new(std::io::ErrorKind::Other, s)),
            port::Error::Store(se) => Error::Store(storage_err_from_port(se)),
            port::Error::StepLocalMsg => Error::StepLocalMsg,
            port::Error::StepPeerNotFound => Error::StepPeerNotFound,
            port::Error::ProposalDropped => Error::ProposalDropped,
            port::Error::ConfigInvalid(s) => Error::ConfigInvalid(s),
            port::Error::CodecError(e) => Error::ConfChangeError(format!("codec: {:?}", e)),
            port::Error::Exists { id, set } => Error::Exists { id, set },
            port::Error::NotExists { id, set } => Error::NotExists { id, set },
            port::Error::ConfChangeError(s) => Error::ConfChangeError(s),
            port::Error::RequestSnapshotDropped => Error::RequestSnapshotDropped,
            other => Error::ConfigInvalid(format!("port: {:?}", other)),
        }
    }

    pub fn res<T>(r: port::Result<T>) -> Result<T> {
        r.map_err(err_from_port)
    }

    /// A TiKV-side id set (`collections::HashSet`, fxhash's hasher) as the port's (its own hasher).
    pub fn port_set(s: &std::collections::HashSet<u64, fxhash::FxBuildHasher>) -> port::HashSet<u64> {
        s.iter().copied().collect()
    }
}

use conv::*;

pub fn vote_resp_msg_type(t: pb::MessageType) -> pb::MessageType {
    msg_type_to_pb(port::vote_resp_msg_type(msg_type_from_pb(t)))
}

/// raft-rs's `is_empty_snap`, over raft-proto's snapshot.
pub fn is_empty_snap(s: &pb::Snapshot) -> bool {
    s.get_metadata().index == 0
}

// ---- Storage ----

/// The persistent state of a node (raft-rs's, over raft-proto's types).
#[derive(Debug, Clone, Default)]
pub struct RaftState {
    pub hard_state: pb::HardState,
    pub conf_state: pb::ConfState,
}

impl RaftState {
    pub fn new(hard_state: pb::HardState, conf_state: pb::ConfState) -> RaftState {
        RaftState { hard_state, conf_state }
    }

    pub fn initialized(&self) -> bool {
        self.conf_state != pb::ConfState::default()
    }
}

/// raft-rs's `Storage`, over raft-proto's types (TiKV's `PeerStorage` implements it unchanged).
pub trait Storage {
    fn initial_state(&self) -> Result<RaftState>;
    fn entries(&self, low: u64, high: u64, max_size: impl Into<Option<u64>>, context: GetEntriesContext)
        -> Result<Vec<pb::Entry>>;
    fn term(&self, idx: u64) -> Result<u64>;
    fn first_index(&self) -> Result<u64>;
    fn last_index(&self) -> Result<u64>;
    fn snapshot(&self, request_index: u64, to: u64) -> Result<pb::Snapshot>;
}

/// A TiKV store as the port's storage.
pub struct PortStore<S>(pub S);

impl<S: Storage> port::Storage for PortStore<S> {
    fn initial_state(&self) -> port::Result<port::RaftState> {
        self.0
            .initial_state()
            .map(|s| port::RaftState { hard_state: hs_from_pb(&s.hard_state), conf_state: cs_from_pb(&s.conf_state) })
            .map_err(err_to_port)
    }

    fn entries(&self, low: u64, high: u64, max_size: impl Into<Option<u64>>, context: GetEntriesContext)
        -> port::Result<Vec<port::eraftpb::Entry>> {
        self.0.entries(low, high, max_size, context).map(entries_from_pb).map_err(err_to_port)
    }

    fn term(&self, idx: u64) -> port::Result<u64> {
        self.0.term(idx).map_err(err_to_port)
    }

    fn first_index(&self) -> port::Result<u64> {
        self.0.first_index().map_err(err_to_port)
    }

    fn last_index(&self) -> port::Result<u64> {
        self.0.last_index().map_err(err_to_port)
    }

    fn snapshot(&self, request_index: u64, to: u64) -> port::Result<port::eraftpb::Snapshot> {
        self.0.snapshot(request_index, to).map(snap_from_pb).map_err(err_to_port)
    }
}

// ---- Ready, LightReady, Status ----

/// raft-rs's `Ready`, its contents converted; `inner` is the port's, its contents taken, kept for `advance*`.
pub struct Ready {
    inner: port::Ready,
    ss: Option<SoftState>,
    hs: Option<pb::HardState>,
    read_states: Vec<ReadState>,
    entries: Vec<pb::Entry>,
    snapshot: pb::Snapshot,
    light: LightReady,
    persisted_messages: Vec<pb::Message>,
}

impl std::fmt::Debug for Ready {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ready")
            .field("number", &self.number())
            .field("ss", &self.ss)
            .field("hs", &self.hs)
            .field("read_states", &self.read_states)
            .field("entries", &self.entries)
            .field("snapshot", &self.snapshot)
            .field("light", &self.light)
            .field("persisted_messages", &self.persisted_messages)
            .field("must_sync", &self.must_sync())
            .finish()
    }
}

/// raft-rs derives it; over the converted contents and the port's number and sync flag.
impl PartialEq for Ready {
    fn eq(&self, o: &Ready) -> bool {
        self.number() == o.number() && self.ss == o.ss && self.hs == o.hs && self.read_states == o.read_states
            && self.entries == o.entries && self.snapshot == o.snapshot && self.light == o.light
            && self.persisted_messages == o.persisted_messages && self.must_sync() == o.must_sync()
    }
}

fn ss_copy(s: &SoftState) -> SoftState {
    SoftState { leader_id: s.leader_id, raft_state: s.raft_state }
}

impl Ready {
    fn from_port(mut r: port::Ready) -> Ready {
        let ss = r.ss().map(ss_copy);
        let hs = r.hs().map(hs_to_pb);
        let read_states = r.take_read_states();
        let entries = entries_to_pb(r.take_entries());
        let snapshot = snap_to_pb(r.snapshot());
        let committed = entries_to_pb(r.take_committed_entries());
        let messages = msgs_to_pb(r.take_messages());
        let persisted_messages = msgs_to_pb(r.take_persisted_messages());
        Ready {
            inner: r,
            ss,
            hs,
            read_states,
            entries,
            snapshot,
            light: LightReady { commit_index: None, committed_entries: committed, messages },
            persisted_messages,
        }
    }

    pub fn number(&self) -> u64 { self.inner.number() }
    pub fn ss(&self) -> Option<&SoftState> { self.ss.as_ref() }
    pub fn hs(&self) -> Option<&pb::HardState> { self.hs.as_ref() }
    pub fn read_states(&self) -> &Vec<ReadState> { &self.read_states }
    pub fn take_read_states(&mut self) -> Vec<ReadState> { std::mem::take(&mut self.read_states) }
    pub fn entries(&self) -> &Vec<pb::Entry> { &self.entries }
    pub fn take_entries(&mut self) -> Vec<pb::Entry> { std::mem::take(&mut self.entries) }
    pub fn snapshot(&self) -> &pb::Snapshot { &self.snapshot }
    pub fn committed_entries(&self) -> &Vec<pb::Entry> { self.light.committed_entries() }
    pub fn take_committed_entries(&mut self) -> Vec<pb::Entry> { self.light.take_committed_entries() }
    pub fn messages(&self) -> &[pb::Message] { self.light.messages() }
    pub fn take_messages(&mut self) -> Vec<pb::Message> { self.light.take_messages() }
    pub fn persisted_messages(&self) -> &[pb::Message] { &self.persisted_messages }
    pub fn take_persisted_messages(&mut self) -> Vec<pb::Message> { std::mem::take(&mut self.persisted_messages) }
    pub fn must_sync(&self) -> bool { self.inner.must_sync() }
}

/// raft-rs's `LightReady`, converted.
#[derive(Default, Debug, PartialEq)]
pub struct LightReady {
    commit_index: Option<u64>,
    committed_entries: Vec<pb::Entry>,
    messages: Vec<pb::Message>,
}

impl LightReady {
    fn from_port(mut l: port::LightReady) -> LightReady {
        LightReady {
            commit_index: l.commit_index(),
            committed_entries: entries_to_pb(l.take_committed_entries()),
            messages: msgs_to_pb(l.take_messages()),
        }
    }

    pub fn commit_index(&self) -> Option<u64> { self.commit_index }
    pub fn committed_entries(&self) -> &Vec<pb::Entry> { &self.committed_entries }
    pub fn take_committed_entries(&mut self) -> Vec<pb::Entry> { std::mem::take(&mut self.committed_entries) }
    pub fn messages(&self) -> &[pb::Message] { &self.messages }
    pub fn take_messages(&mut self) -> Vec<pb::Message> { std::mem::take(&mut self.messages) }
}

/// raft-rs's `Status`, its hard state converted.
#[derive(Default)]
pub struct Status<'a> {
    pub id: u64,
    pub hs: pb::HardState,
    pub ss: SoftState,
    pub applied: u64,
    pub progress: Option<&'a ProgressTracker>,
}

// ---- RawNode ----

/// raft-rs's `RawNode` over the port's: derefs to it (TiKV's direct reads and writes of `raft`), and defines every
/// method TiKV calls with raft-rs's signature.
pub struct RawNode<T: Storage> {
    inner: port::RawNode<PortStore<T>>,
}

impl<T: Storage> Deref for RawNode<T> {
    type Target = port::RawNode<PortStore<T>>;
    fn deref(&self) -> &Self::Target { &self.inner }
}

impl<T: Storage> DerefMut for RawNode<T> {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.inner }
}

/// Only `is_some` of `RawNode::snap` is read by TiKV (`has_pending_snapshot`); the reference handed out is a stand-in.
static PENDING_SNAP: std::sync::LazyLock<pb::Snapshot> = std::sync::LazyLock::new(pb::Snapshot::default);

impl<T: Storage> RawNode<T> {
    /// The port's unit logger stands for TiKV's (the port does not log).
    pub fn new(config: &Config, store: T, _logger: &slog::Logger) -> Result<Self> {
        res(port::RawNode::new(config, PortStore(store), &port::shims::slog::Logger)).map(|inner| RawNode { inner })
    }

    pub fn set_priority(&mut self, priority: i64) { self.inner.set_priority(priority) }
    pub fn tick(&mut self) -> bool { self.inner.tick() }
    pub fn campaign(&mut self) -> Result<()> { res(self.inner.campaign()) }

    pub fn propose(&mut self, context: impl Into<bytes::Bytes>, data: impl Into<bytes::Bytes>) -> Result<()> {
        res(self.inner.propose(bytes_from_pb(context.into()), bytes_from_pb(data.into())))
    }

    pub fn ping(&mut self) { self.inner.ping() }

    pub fn propose_conf_change(&mut self, context: impl Into<bytes::Bytes>, cc: impl ConfChangeI) -> Result<()> {
        let ctx = bytes_from_pb(context.into());
        match cc.as_v1() {
            Some(v1) => res(self.inner.propose_conf_change(ctx, cc_from_pb(v1))),
            None => res(self.inner.propose_conf_change(ctx, cc2_from_pb(&cc.as_v2()))),
        }
    }

    pub fn apply_conf_change(&mut self, cc: &impl ConfChangeI) -> Result<pb::ConfState> {
        let v2: Cow<'_, pb::ConfChangeV2> = cc.as_v2();
        res(self.inner.apply_conf_change(&cc2_from_pb(&v2))).map(|cs| cs_to_pb(&cs))
    }

    pub fn step(&mut self, m: pb::Message) -> Result<()> { res(self.inner.step(msg_from_pb(m))) }
    pub fn on_entries_fetched(&mut self, context: GetEntriesContext) { self.inner.on_entries_fetched(context) }
    pub fn ready(&mut self) -> Ready { Ready::from_port(self.inner.ready()) }
    pub fn has_ready(&self) -> bool { self.inner.has_ready() }
    pub fn on_persist_ready(&mut self, number: u64) { self.inner.on_persist_ready(number) }
    pub fn advance(&mut self, rd: Ready) -> LightReady { LightReady::from_port(self.inner.advance(rd.inner)) }
    pub fn advance_append(&mut self, rd: Ready) -> LightReady { LightReady::from_port(self.inner.advance_append(rd.inner)) }
    pub fn advance_append_async(&mut self, rd: Ready) { self.inner.advance_append_async(rd.inner) }
    pub fn advance_apply(&mut self) { self.inner.advance_apply() }
    pub fn advance_apply_to(&mut self, applied: u64) { self.inner.advance_apply_to(applied) }
    pub fn snap(&self) -> Option<&pb::Snapshot> { self.inner.snap().map(|_| &*PENDING_SNAP) }

    pub fn status(&self) -> Status<'_> {
        let s = self.inner.status();
        Status { id: s.id, hs: hs_to_pb(&s.hs), ss: ss_copy(&s.ss), applied: s.applied, progress: s.progress }
    }

    pub fn report_unreachable(&mut self, id: u64) { self.inner.report_unreachable(id) }
    pub fn report_snapshot(&mut self, id: u64, status: SnapshotStatus) { self.inner.report_snapshot(id, status) }
    pub fn request_snapshot(&mut self) -> Result<()> { res(self.inner.request_snapshot()) }
    pub fn transfer_leader(&mut self, transferee: u64) { self.inner.transfer_leader(transferee) }

    pub fn read_index(&mut self, rctx: impl Into<bytes::Bytes>) {
        self.inner.read_index(Vec::<u8>::from(rctx.into()))
    }

    pub fn store(&self) -> &T { &self.inner.store().0 }
    pub fn mut_store(&mut self) -> &mut T { &mut self.inner.mut_store().0 }
    pub fn skip_bcast_commit(&mut self, skip: bool) { self.inner.skip_bcast_commit(skip) }
    pub fn set_batch_append(&mut self, batch_append: bool) { self.inner.set_batch_append(batch_append) }
}

// ---- Changer, util ----

/// raft-rs's `Changer` over raft-proto's conf changes (TiKV's `check_conf_change` runs it on a clone of the tracker).
pub struct Changer<'a>(port::Changer<'a>);

impl<'a> Changer<'a> {
    pub fn new(tracker: &'a ProgressTracker) -> Changer<'a> { Changer(port::Changer::new(tracker)) }

    pub fn enter_joint(&self, auto_leave: bool, ccs: &[pb::ConfChangeSingle])
        -> Result<(port::TrackerConfiguration, MapChange)> {
        let v: Vec<_> = ccs.iter().map(ccs_from_pb).collect();
        res(self.0.enter_joint(auto_leave, &v))
    }

    pub fn leave_joint(&self) -> Result<(port::TrackerConfiguration, MapChange)> {
        res(self.0.leave_joint())
    }

    pub fn simple(&mut self, ccs: &[pb::ConfChangeSingle])
        -> Result<(port::TrackerConfiguration, MapChange)> {
        let v: Vec<_> = ccs.iter().map(ccs_from_pb).collect();
        res(self.0.simple(&v))
    }
}

pub mod util {
    use super::pb::{Entry, Message};
    use protobuf::Message as PbMessage;

    pub use crate::ports::raftrs::util::{majority, Union};

    /// raft-rs's `limit_size` (src/util.rs at the pin), over raft-proto's messages.
    pub fn limit_size<T: PbMessage + Clone>(entries: &mut Vec<T>, max: Option<u64>) {
        if entries.len() <= 1 {
            return;
        }
        let max = match max {
            None | Some(super::NO_LIMIT) => return,
            Some(max) => max,
        };
        let mut size = 0;
        let limit = entries
            .iter()
            .take_while(|&e| {
                if size == 0 {
                    size += u64::from(e.compute_size());
                    return true;
                }
                size += u64::from(e.compute_size());
                size <= max
            })
            .count();
        entries.truncate(limit);
    }

    /// raft-rs's `is_continuous_ents`.
    pub fn is_continuous_ents(msg: &Message, ents: &[Entry]) -> bool {
        if !msg.entries.is_empty() && !ents.is_empty() {
            let expected_next_idx = msg.entries.last().unwrap().index + 1;
            return expected_next_idx == ents.first().unwrap().index;
        }
        true
    }

    /// raft-rs's `entry_approximate_size`.
    pub fn entry_approximate_size(e: &Entry) -> usize {
        e.data.len() + e.context.len() + 12
    }
}
