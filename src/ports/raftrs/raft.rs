//! Port of raft-rs `src/raft.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs-port-audit.md §4.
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

use crate::ports::raftrs::shims::cmp;
use std::ops::{Deref, DerefMut};

use crate::ports::raftrs::eraftpb::{
    ConfChange, ConfChangeV2, ConfState, Entry, EntryType, HardState, Message, MessageType,
    Snapshot,
};
use crate::ports::raftrs::shims::raft_proto::protocompat::*;
use crate::ports::raftrs::shims::raft_proto::ConfChangeI;
use crate::ports::raftrs::shims::rand::Rng;
use crate::ports::raftrs::shims::slog::Logger;

#[cfg(feature = "failpoints")]
use crate::ports::raftrs::shims::fail::fail_point;
use crate::ports::raftrs::shims::slog::{debug, error, info, o, trace};

use super::errors::{Error, Result, StorageError};
use super::raft_log::RaftLog;
use super::read_only::{ReadOnly, ReadOnlyOption, ReadState};
use super::storage::{GetEntriesContext, GetEntriesFor, Storage};
use super::Config;
use crate::ports::raftrs::confchange::Changer;
use crate::ports::raftrs::quorum::VoteResult;
use crate::ports::raftrs::util;
use crate::ports::raftrs::util::NO_LIMIT;
use crate::ports::raftrs::{confchange, Progress, ProgressState, ProgressTracker};

// CAMPAIGN_PRE_ELECTION represents the first phase of a normal election when
// Config.pre_vote is true.
#[doc(hidden)]
pub const CAMPAIGN_PRE_ELECTION: &[u8] = b"CampaignPreElection";
#[doc(hidden)]
// CAMPAIGN_ELECTION represents a normal (time-based) election (the second phase
// of the election when Config.pre_vote is true).
#[doc(hidden)]
pub const CAMPAIGN_ELECTION: &[u8] = b"CampaignElection";
#[doc(hidden)]
// CAMPAIGN_TRANSFER represents the type of leader transfer.
#[doc(hidden)]
pub const CAMPAIGN_TRANSFER: &[u8] = b"CampaignTransfer";

/// The role of the node.

use vstd::prelude::*;
use crate::protocol::Raft::ghost_log::Entry as GhostEntry;
use crate::protocol::Raft::types::LConstants;

verus! {

broadcast use crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers; // [port, T7] the hasher's validity axiom

/// A constant represents invalid id of raft.
pub const INVALID_ID: u64 = 0;
/// A constant represents invalid index of raft log.
pub const INVALID_INDEX: u64 = 0;

#[derive(Debug, PartialEq, Eq, Clone, Copy, Default, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub enum StateRole {
    /// The node is a follower of the leader.
    #[default]
    Follower,
    /// The node could become a leader.
    Candidate,
    /// The node is a leader.
    Leader,
    /// The node could become a candidate, if `prevote` is enabled.
    PreCandidate,
}

/// A constant represents invalid id of raft.
/// A constant represents invalid index of raft log.

/// SoftState provides state that is useful for logging and debugging.
/// The state is volatile and does not need to be persisted to the WAL.
#[derive(Default, PartialEq, Eq, Debug, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub struct SoftState {
    /// The potential leader of the cluster.
    pub leader_id: u64,
    /// The soft role this node may take.
    pub raft_state: StateRole,
}

/// UncommittedState is used to keep track of information of uncommitted
/// log entries on 'leader' node
// [port, T9] `pub` (Verus: a struct with any private field is opaque to open specs)
pub struct UncommittedState {
    /// Specify maximum of uncommitted entry size.
    /// When this limit is reached, all proposals to append new log will be dropped
    pub max_uncommitted_size: usize,

    /// Record current uncommitted entries size.
    pub uncommitted_size: usize,

    /// Record index of last log entry when node becomes leader from candidate.
    /// See https://github.com/tikv/raft-rs/pull/398#discussion_r502417531 for more detail
    pub last_log_tail_index: u64,
}

impl UncommittedState {
    #[inline]
    pub fn is_no_limit(&self) -> (r: bool)
        ensures r == (self.max_uncommitted_size == usize::MAX),
    {
        self.max_uncommitted_size == NO_LIMIT as usize
    }

    pub fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> bool {
        // fast path
        if self.is_no_limit() {
            return true;
        }

        // [port, T3] `iter().map(..).sum()` as an index loop; the sum saturates (LO)
        let mut size: usize = 0;
        for i in 0..ents.len() {
            size = size.saturating_add(ents[i].get_data().len());
        }

        // 1. we should never drop an entry without any data(eg. leader election)
        // 2. we should allow at least one uncommitted entry
        // 3. add these entries will not cause size overlimit
        // [port, T3-LO] `size + self.uncommitted_size` saturates: with the limit
        // below usize::MAX (checked above) a saturated sum is never accepted.
        if size == 0
            || self.uncommitted_size == 0
            || size.saturating_add(self.uncommitted_size) <= self.max_uncommitted_size
        {
            self.uncommitted_size += size;
            true
        } else {
            false
        }
    }

    pub fn maybe_reduce_uncommitted_size(&mut self, ents: &[Entry]) -> bool {
        // fast path
        if self.is_no_limit() || ents.is_empty() {
            return true;
        }

        // user may advance a 'Ready' which is generated before this node becomes leader
        // [port, T3] `iter().skip_while(..).map(..).sum()` as an index loop with a
        // skipping flag; the sum saturates (LO)
        let mut size: usize = 0;
        let mut skipping = true;
        for i in 0..ents.len() {
            if skipping && ents[i].index <= self.last_log_tail_index {
            } else {
                skipping = false;
                size = size.saturating_add(ents[i].get_data().len());
            }
        }

        if size > self.uncommitted_size {
            self.uncommitted_size = 0;
            false
        } else {
            self.uncommitted_size -= size;
            true
        }
    }
}

/// The core struct of raft consensus.
///
/// It's a helper struct to get around rust borrow checks.
// [port, T9] all fields `pub` (see UncommittedState)
pub struct RaftCore<T: Storage> {
    /// The current election term.
    pub term: u64,

    /// Which peer this raft is voting for.
    pub vote: u64,

    /// The ID of this node.
    pub id: u64,

    /// The current read states.
    pub read_states: Vec<ReadState>,

    /// The persistent log.
    pub raft_log: RaftLog<T>,

    /// The maximum number of messages that can be inflight.
    pub max_inflight: usize,

    /// The maximum length (in bytes) of all the entries.
    pub max_msg_size: u64,

    /// The peer is requesting snapshot, it is the index that the follower
    /// needs it to be included in a snapshot.
    pub pending_request_snapshot: u64,

    /// The current role of this node.
    pub state: StateRole,

    /// Indicates whether state machine can be promoted to leader,
    /// which is true when it's a voter and its own id is in progress list.
    pub promotable: bool,

    /// The leader id.
    pub leader_id: u64,

    /// ID of the leader transfer target when its value is not None.
    ///
    /// If this is Some(id), we follow the procedure defined in raft thesis 3.10.
    pub lead_transferee: Option<u64>,

    /// Only one conf change may be pending (in the log, but not yet
    /// applied) at a time. This is enforced via `pending_conf_index`, which
    /// is set to a value >= the log index of the latest pending
    /// configuration change (if any). Config changes are only allowed to
    /// be proposed if the leader's applied index is greater than this
    /// value.
    ///
    /// This value is conservatively set in cases where there may be a configuration change pending,
    /// but scanning the log is possibly expensive. This implies that the index stated here may not
    /// necessarily be a config change entry, and it may not be a `BeginMembershipChange` entry, even if
    /// we set this to one.
    pub pending_conf_index: u64,

    /// The queue of read-only requests.
    pub read_only: ReadOnly,

    /// Ticks since it reached last electionTimeout when it is leader or candidate.
    /// Number of ticks since it reached last electionTimeout or received a
    /// valid message from current leader when it is a follower.
    pub election_elapsed: usize,

    /// Number of ticks since it reached last heartbeatTimeout.
    /// only leader keeps heartbeatElapsed.
    pub heartbeat_elapsed: usize,

    /// Whether to check the quorum
    pub check_quorum: bool,

    /// Enable the prevote algorithm.
    ///
    /// This enables a pre-election vote round on Candidates prior to disrupting the cluster.
    ///
    /// Enable this if greater cluster stability is preferred over faster elections.
    pub pre_vote: bool,

    pub skip_bcast_commit: bool,
    pub batch_append: bool,
    pub disable_proposal_forwarding: bool,

    pub heartbeat_timeout: usize,
    pub election_timeout: usize,

    // randomized_election_timeout is a random number between
    // [min_election_timeout, max_election_timeout - 1]. It gets reset
    // when raft changes its state to follower or candidate.
    pub randomized_election_timeout: usize,
    pub min_election_timeout: usize,
    pub max_election_timeout: usize,

    /// The logger for the raft structure.
    pub logger: crate::ports::raftrs::shims::slog::Logger,

    /// The election priority of this node.
    pub priority: i64,

    /// Track uncommitted log entry on this node.
    pub uncommitted_state: UncommittedState,

    /// Max size per committed entries in a `Read`.
    pub max_committed_size_per_ready: u64,
}

/// A struct that represents the raft consensus itself. Stores details concerning the current
/// and possible state the system can take.
// [port, T9] `prs` made `pub` (see UncommittedState)
pub struct Raft<T: Storage> {
    pub prs: ProgressTracker,

    /// The list of messages.
    pub msgs: Vec<Message>,
    /// Internal raftCore.
    pub r: RaftCore<T>,

    // [port, A3] The ghost log and its coupling (coupling.rs). Ghost fields
    // are erased at compile time; they add no runtime state.
    /// The ghost log: what this node did, in the spec's vocabulary.
    pub log: Ghost<Seq<GhostEntry>>,
    /// The spec constants this node is bound to (`c_bound`).
    pub c: Ghost<LConstants>,
    /// V1: the spec's `votes_granted`, frozen outside Candidate.
    pub votes_g: Ghost<Set<int>>,
    /// V2: the spec's `match_index`, frozen outside Leader.
    pub match_g: Ghost<Map<u64, u64>>,
    /// V3: the spec's `next_index`, a pure ghost shadow.
    pub next_g: Ghost<Map<u64, u64>>,
}

impl<T: Storage> Deref for Raft<T> {
    type Target = RaftCore<T>;

    #[inline]
    fn deref(&self) -> (out: &RaftCore<T>)
        ensures *out == self.r,
    {
        &self.r
    }
}

} // verus!

// [port, T4-a] `impl DerefMut for Raft<T>` removed: Verus models reads through
// `Deref` precisely but not writes through `DerefMut`; the write sites are
// spelled `self.r.<field>` instead (T4-b), as raft-rs itself already does
// in 45 places.

#[allow(dead_code)] // ensure Raft<T> is always Send
trait AssertSend: Send {}
impl<T: Storage + Send> AssertSend for Raft<T> {}

verus! {

impl<T: Storage> RaftCore<T> {
    /// [port, A2] Well-formedness of the core: the log is well-formed, the
    /// term and the inflight window leave room for the increments raft-rs
    /// performs, and the election timer range is non-empty.
    pub open spec fn wf(&self) -> bool {
        &&& self.raft_log.wf()
        &&& self.term < u64::MAX
        &&& self.max_inflight <= usize::MAX / 2
        &&& self.min_election_timeout < self.max_election_timeout
    }
}

/// [port, A3] The message types the first-submission gate keeps off the
/// wire (`RawNode::gated_msg_type` decides it in exec).
pub open spec fn gated_msg_type_spec(t: MessageType) -> bool {
    ||| t == MessageType::MsgSnapshot
    ||| t == MessageType::MsgSnapStatus
    ||| t == MessageType::MsgTransferLeader
    ||| t == MessageType::MsgTimeoutNow
    ||| t == MessageType::MsgReadIndex
    ||| t == MessageType::MsgReadIndexResp
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestPreVoteResponse
    ||| t == MessageType::MsgCheckQuorum
}

/// [port, A3] raw_node.rs `is_response_msg`, as a spec.
pub open spec fn is_response_msg_spec(t: MessageType) -> bool {
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgHeartbeatResponse
    ||| t == MessageType::MsgUnreachable
    ||| t == MessageType::MsgRequestPreVoteResponse
}

/// [port, A3] The responses that travel on the wire inside the gate.
pub open spec fn wire_response_msg_spec(t: MessageType) -> bool {
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgHeartbeatResponse
}

/// [port, A2] Validity of an incoming append (`MsgAppend`): entries are
/// contiguous from `index + 1` and stay inside the index space. This is the
/// documented contract of `RaftLog::maybe_append`; a host must check it on
/// messages coming off the wire.
pub open spec fn append_msg_wf(m: Message) -> bool {
    &&& forall|i: int| 0 <= i < m.entries@.len() ==> #[trigger] m.entries@[i].index == m.index + 1 + i
    &&& m.index + 1 + m.entries@.len() <= u64::MAX
}

/// [port, A3] `append_msg_wf` decided in exec: the entries are contiguous
/// from `index + 1` and stay inside the index space.
pub fn append_msg_ok(m: &Message) -> (r: bool)
    ensures r ==> append_msg_wf(*m),
{
    let n = m.entries.len();
    if m.index == u64::MAX || (n as u64) > u64::MAX - 1 - m.index {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == m.entries@.len(),
            m.index + 1 + n <= u64::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] m.entries@[j].index == m.index + 1 + j,
        decreases n - i,
    {
        if m.entries[i].index != m.index + 1 + (i as u64) {
            return false;
        }
        i += 1;
    }
    true
}

/// [port, T3] `campaign`'s byte-string tag as an enum (byte-string constants
/// are outside the Verus subset; the `&'static [u8]` entry point is kept as
/// an external wrapper for the tests).
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)]
pub enum CampaignType {
    PreElection,
    Election,
    Transfer,
}

/// `CAMPAIGN_TRANSFER` as an owned context (see `CampaignType`).
#[verifier::external_body]
pub fn campaign_transfer_context() -> crate::ports::raftrs::eraftpb::Bytes {
    std::sync::Arc::new(CAMPAIGN_TRANSFER.to_vec())
}

fn new_message(to: u64, field_type: MessageType, from: Option<u64>) -> (m: Message)
    ensures m.msg_type == field_type, m.to == to, m.term == 0, m.entries@.len() == 0,
{
    let mut m = Message::default();
    m.to = to;
    if let Some(id) = from {
        m.from = id;
    }
    m.set_msg_type(field_type);
    m
}

fn get_priority(m: &Message) -> i64 {
    if m.priority != 0 {
        m.priority
    } else {
        // [port, T3] `i64::try_from(x).unwrap_or(i64::MAX)` spelled out
        if m.deprecated_priority <= i64::MAX as u64 { m.deprecated_priority as i64 } else { i64::MAX }
    }
}

/// Maps vote and pre_vote message types to their correspond responses.
pub fn vote_resp_msg_type(t: MessageType) -> MessageType {
    match t {
        MessageType::MsgRequestVote => MessageType::MsgRequestVoteResponse,
        MessageType::MsgRequestPreVote => MessageType::MsgRequestPreVoteResponse,
        _ => panic!("Not a vote message: {t:?}"),
    }
}

impl<T: Storage> Raft<T> {
    /// [port, A2] Well-formedness of a raft node: the log and the progress
    /// tracker are well-formed, the term and the tick bounds leave room for
    /// the increments raft-rs performs, and a non-follower is promotable
    /// (its own id is tracked), which is what `become_leader` relies on.
    pub open spec fn wf(&self) -> bool {
        &&& self.r.wf()
        &&& self.prs.wf()
        &&& self.r.promotable ==> self.prs.progress@.contains_key(self.r.id)
        &&& self.r.state != StateRole::Follower ==> self.r.promotable
    }

    /// [port, A2] Room for one more appended entry (`become_leader` appends
    /// an empty entry; a proposal appends `entries.len()`).
    pub open spec fn index_headroom(&self) -> bool {
        self.r.raft_log.spec_last_index() + 2 <= u64::MAX
    }

    /// [port, A2] Room for one more election: `become_candidate` bumps the
    /// term, `become_leader` appends one entry. raft-rs would wrap here
    /// (latent overflow, audit §4.3); the port surfaces it as a precondition
    /// on the election entry points (`step`, `tick`, `campaign`).
    pub open spec fn headroom(&self) -> bool {
        &&& self.r.term < u64::MAX - 1
        &&& self.index_headroom()
    }

    /// [port, A2] Precondition of `step`: what a message may ask of the node.
    /// The term must fit (a higher term is adopted verbatim), an election
    /// request needs `headroom` and a promotable node, a vote response may
    /// finish an election, a proposal appends its entries, an append must be
    /// well-formed (`append_msg_wf`). Everything else is unconditional.
    pub open spec fn step_pre(&self, m: Message) -> bool {
        &&& m.term < u64::MAX
        // [A3] the first-submission gate: types the host never delivers
        &&& !gated_msg_type_spec(m.msg_type)
        // [A3] a wire response is from a configured peer (RawNode::step's
        // own check, made a condition of the verified region's entry)
        &&& wire_response_msg_spec(m.msg_type) ==> self.prs.progress@.contains_key(m.from)
        // [A3] a heartbeat response carries no read-index context (read
        // states are outside the gate)
        &&& m.msg_type == MessageType::MsgHeartbeatResponse ==> m.context@.len() == 0
        &&& m.msg_type == MessageType::MsgHup ==> self.headroom() && self.r.promotable && m.term < u64::MAX - 1
        &&& m.msg_type == MessageType::MsgTimeoutNow ==> self.r.promotable ==> self.headroom() && m.term < u64::MAX - 1
        &&& m.msg_type == MessageType::MsgAppendResponse ==> m.index < u64::MAX && m.reject_hint < u64::MAX
            // [A3 pre-audit B4] a success response reports a position of this log
            // (raft-rs trusts the sender; the spec's LHandleAppendResponse needs it)
            && (!m.reject ==> m.index <= self.r.raft_log.spec_last_index())
        &&& (m.msg_type == MessageType::MsgRequestVoteResponse || m.msg_type == MessageType::MsgRequestPreVoteResponse)
            ==> self.index_headroom() && (self.r.state == StateRole::PreCandidate ==> self.r.term < u64::MAX - 1)
        &&& m.msg_type == MessageType::MsgPropose ==> self.r.raft_log.spec_last_index() + 1 + m.entries@.len() <= u64::MAX
        &&& m.msg_type == MessageType::MsgAppend ==> append_msg_wf(m)
            // [A3 pre-audit B6/B10] one entry per message (the spec's payload), and a
            // real term behind a non-zero prev (raft-rs's `term()` answers 0 past the
            // end, which would make a bogus prev "match" and then abort in the append)
            && m.entries@.len() <= 1
            && (m.index > 0 ==> m.log_term > 0)
        // a read-index request carries its context as the single entry (raft-rs indexes it)
        &&& m.msg_type == MessageType::MsgReadIndex ==> m.entries@.len() > 0
    }

    /// Creates a new raft for use on the node.
    // [port, A2 trusted] `new` stays external (`confchange::restore`, `?` on a
    // storage error). The contract records what the verified region relies on;
    // its assumptions: the stored hard state carries a term below u64::MAX and
    // `confchange::restore` leaves every progress well-formed.
    // [A3] The contract also records the start state the body establishes:
    // the log is the store's (empty unstable window), the node is a Follower,
    // and on a zero hard state with `applied == 0` the term, vote and commit
    // index are their initial values (`load_state` / `commit_apply` are
    // skipped). What `new_gated` in raw_node.rs turns into LInit.
    #[allow(clippy::new_ret_no_self)]
    #[verifier::external_body]
    pub fn new(c: &Config, store: T, logger: &Logger) -> (r: Result<Self>)
        requires store.wf(), c.max_inflight_msgs <= usize::MAX / 2, c.applied < u64::MAX,
        ensures r is Ok ==> {
            let n = r.unwrap();
            &&& n.wf()
            &&& n.r.id == c.id
            &&& n.r.state == StateRole::Follower
            &&& n.r.raft_log.store == store
            &&& n.r.raft_log.unstable.entries.len() == 0
            &&& n.r.raft_log.unstable.snapshot is None
            &&& n.r.raft_log.spec_last_index() == store.spec_last_index()
            // [A3] the literal's fixed fields and the config it copies
            &&& n.msgs@.len() == 0
            &&& n.r.pending_request_snapshot == INVALID_INDEX
            &&& n.r.lead_transferee is None
            &&& n.r.pre_vote == c.pre_vote
            &&& n.r.check_quorum == c.check_quorum
            &&& n.r.max_msg_size == c.max_size_per_msg
            &&& n.r.skip_bcast_commit == c.skip_bcast_commit
            &&& n.r.batch_append == c.batch_append
            &&& n.r.disable_proposal_forwarding == c.disable_proposal_forwarding
            // [A3] `confchange::restore` gives every configured id a progress
            &&& n.prs.progress@.dom() == n.prs.conf.voters.incoming_view()
                + n.prs.conf.voters.outgoing_view() + n.prs.conf.learners@
            // [A3] the ghost fields start empty (coupling.rs)
            &&& n.log@ == Seq::<GhostEntry>::empty()
            &&& n.votes_g@ == Set::<int>::empty()
            &&& n.match_g@ == Map::<u64, u64>::empty()
            &&& n.next_g@ == Map::<u64, u64>::empty()
            &&& (store.spec_hard_state() == (HardState { term: 0, vote: 0, commit: 0 }) && c.applied == 0 ==> {
                &&& n.r.term == 0
                &&& n.r.vote == INVALID_ID
                &&& n.r.raft_log.committed == store.spec_first_index() - 1
                &&& n.prs.votes@ == Map::<u64, bool>::empty()
            })
        },
    {
        c.validate()?;
        let logger = logger.new(o!("raft_id" => c.id));
        let raft_state = store.initial_state()?;
        let conf_state = &raft_state.conf_state;
        let voters = &conf_state.voters;
        let learners = &conf_state.learners;

        let mut r = Raft {
            prs: ProgressTracker::with_capacity(voters.len(), learners.len(), c.max_inflight_msgs),
            msgs: Default::default(),
            log: Ghost(Seq::empty()),
            c: Ghost(LConstants { servers: Set::empty(), quorum_size: 0, my_id: 0 }),
            votes_g: Ghost(Set::empty()),
            match_g: Ghost(Map::empty()),
            next_g: Ghost(Map::empty()),
            r: RaftCore {
                id: c.id,
                read_states: Default::default(),
                raft_log: RaftLog::new(store, logger.clone(), c),
                max_inflight: c.max_inflight_msgs,
                max_msg_size: c.max_size_per_msg,
                pending_request_snapshot: INVALID_INDEX,
                state: StateRole::Follower,
                promotable: false,
                check_quorum: c.check_quorum,
                pre_vote: c.pre_vote,
                read_only: ReadOnly::new(c.read_only_option),
                heartbeat_timeout: c.heartbeat_tick,
                election_timeout: c.election_tick,
                leader_id: Default::default(),
                lead_transferee: None,
                term: Default::default(),
                election_elapsed: Default::default(),
                pending_conf_index: Default::default(),
                vote: Default::default(),
                heartbeat_elapsed: Default::default(),
                randomized_election_timeout: Default::default(),
                min_election_timeout: c.min_election_tick(),
                max_election_timeout: c.max_election_tick(),
                skip_bcast_commit: c.skip_bcast_commit,
                batch_append: c.batch_append,
                logger,
                priority: c.priority,
                uncommitted_state: UncommittedState {
                    max_uncommitted_size: c.max_uncommitted_size as usize,
                    uncommitted_size: 0,
                    last_log_tail_index: 0,
                },
                max_committed_size_per_ready: c.max_committed_size_per_ready,
                disable_proposal_forwarding: c.disable_proposal_forwarding,
            },
        };
        confchange::restore(&mut r.prs, r.r.raft_log.last_index(), conf_state)?;
        let new_cs = r.post_conf_change();
        if !crate::ports::raftrs::shims::raft_proto::conf_state_eq(&new_cs, conf_state) {
            fatal!(
                r.logger,
                "invalid restore: {:?} != {:?}",
                conf_state,
                new_cs
            );
        }

        if raft_state.hard_state != HardState::default() {
            r.load_state(&raft_state.hard_state);
        }
        if c.applied > 0 {
            // at initialize, it is possible that applied_index > committed_index,
            // so we should skip the check at `commit_apply`.
            r.commit_apply_internal(c.applied, true);
        }
        r.become_follower(r.term, INVALID_ID);

        info!(
            r.logger,
            "newRaft";
            "term" => r.term,
            "commit" => r.raft_log.committed,
            "applied" => r.raft_log.applied,
            "last index" => r.raft_log.last_index(),
            "last term" => r.raft_log.last_term(),
            "peers" => ?r.prs.conf().voters,
        );
        Ok(r)
    }

    /// Sets priority of node.
    pub fn set_priority(&mut self, priority: i64)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.priority = priority;
    }

    /// Creates a new raft for use on the node with the default logger.
    ///
    /// The default logger is an `slog` to `log` adapter.
    #[allow(clippy::new_ret_no_self)]
    #[cfg(feature = "default-logger")]
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn with_default_logger(c: &Config, store: T) -> Result<Self> {
        Self::new(c, store, &crate::ports::raftrs::default_logger())
    }

    /// Grabs an immutable reference to the store.
    #[inline]
    pub fn store(&self) -> (out: &T)
        ensures *out == self.r.raft_log.store,
    {
        &self.raft_log.store
    }

    /// Grabs a mutable reference to the store.
    #[inline]
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn mut_store(&mut self) -> &mut T
        requires old(self).wf(),
        ensures self.wf(),
    {
        &mut self.r.raft_log.store
    }

    /// Grabs a reference to the snapshot
    #[inline]
    pub fn snap(&self) -> Option<&Snapshot> {
        self.raft_log.unstable.snapshot.as_ref()
    }

    /// Returns the number of pending read-only messages.
    #[inline]
    pub fn pending_read_count(&self) -> usize {
        self.read_only.pending_read_count()
    }

    /// Returns how many read states exist.
    #[inline]
    pub fn ready_read_count(&self) -> usize {
        self.read_states.len()
    }

    /// Returns a value representing the softstate at the time of calling.
    pub fn soft_state(&self) -> SoftState {
        SoftState {
            leader_id: self.leader_id,
            raft_state: self.state,
        }
    }

    /// Returns a value representing the hardstate at the time of calling.
    pub fn hard_state(&self) -> HardState {
        let mut hs = HardState::default();
        hs.term = self.term;
        hs.vote = self.vote;
        hs.commit = self.raft_log.committed;
        hs
    }

    /// Returns whether the current raft is in lease.
    pub fn in_lease(&self) -> bool {
        self.state == StateRole::Leader && self.check_quorum
    }

    /// For testing leader lease
    #[doc(hidden)]
    pub fn set_randomized_election_timeout(&mut self, t: usize)
        requires old(self).wf(),
        ensures self.wf(),
    {
        assert!(self.min_election_timeout <= t && t < self.max_election_timeout);
        self.r.randomized_election_timeout = t;
    }

    /// Fetch the length of the election timeout.
    pub fn election_timeout(&self) -> usize {
        self.election_timeout
    }

    /// Fetch the length of the heartbeat timeout
    pub fn heartbeat_timeout(&self) -> usize {
        self.heartbeat_timeout
    }

    /// Fetch the number of ticks elapsed since last heartbeat.
    pub fn heartbeat_elapsed(&self) -> usize {
        self.heartbeat_elapsed
    }

    /// Return the length of the current randomized election timeout.
    pub fn randomized_election_timeout(&self) -> usize {
        self.randomized_election_timeout
    }

    /// Set whether skip broadcast empty commit messages at runtime.
    #[inline]
    pub fn skip_bcast_commit(&mut self, skip: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.skip_bcast_commit = skip;
    }

    /// Set whether batch append msg at runtime.
    #[inline]
    pub fn set_batch_append(&mut self, batch_append: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.batch_append = batch_append;
    }

    /// Configures group commit.
    ///
    /// If group commit is enabled, only logs replicated to at least two
    /// different groups are committed.
    ///
    /// You should use `assign_commit_groups` to configure peer groups.
    pub fn enable_group_commit(&mut self, enable: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.mut_prs().enable_group_commit(enable);
        if StateRole::Leader == self.state && !enable && self.maybe_commit() {
            self.bcast_append();
        }
    }

    /// Whether enable group commit.
    pub fn group_commit(&self) -> bool {
        self.prs().group_commit()
    }

    /// Assigns groups to peers.
    ///
    /// The tuple is (`peer_id`, `group_id`). `group_id` should be larger than 0.
    ///
    /// The group information is only stored in memory. So you need to configure
    /// it every time a raft state machine is initialized or a snapshot is applied.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn assign_commit_groups(&mut self, ids: &[(u64, u64)])
        requires old(self).wf(),
        ensures self.wf(),
    {
        let prs = self.mut_prs();
        for (peer_id, group_id) in ids {
            assert!(*group_id > 0);
            if let Some(pr) = prs.get_mut(*peer_id) {
                pr.commit_group_id = *group_id;
            } else {
                continue;
            }
        }
        if StateRole::Leader == self.state && self.group_commit() && self.maybe_commit() {
            self.bcast_append();
        }
    }

    /// Removes all commit group configurations.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn clear_commit_group(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        for (_, pr) in self.mut_prs().iter_mut() {
            pr.commit_group_id = 0;
        }
    }

    /// Checks whether the raft group is using group commit and consistent
    /// over group.
    ///
    /// If it can't get a correct answer, `None` is returned.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn check_group_commit_consistent(&mut self) -> Option<bool>
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.state != StateRole::Leader {
            return None;
        }
        // Previous leader may have reach consistency already.
        //
        // check applied_index instead of committed_index to avoid pending conf change.
        if !self.apply_to_current_term() {
            return None;
        }
        let (index, use_group_commit) = self.mut_prs().maximal_committed_index();
        debug!(
            self.logger,
            "check group commit consistent";
            "index" => index,
            "use_group_commit" => use_group_commit,
            "committed" => self.raft_log.committed
        );
        Some(use_group_commit && index == self.raft_log.committed)
    }

    /// Checks if logs are committed to its term.
    ///
    /// The check is useful usually when raft is leader.
    pub fn commit_to_current_term(&self) -> bool
        requires self.wf(),
    {
        // [port, T3] `is_ok_and(closure)` as a match
        match self.raft_log.term(self.raft_log.committed) { Ok(t) => t == self.term, Err(_) => false }
    }

    /// Checks if logs are applied to current term.
    pub fn apply_to_current_term(&self) -> bool
        requires self.wf(),
    {
        // [port, T3] `is_ok_and(closure)` as a match
        match self.raft_log.term(self.raft_log.applied) { Ok(t) => t == self.term, Err(_) => false }
    }

    /// Set `max_committed_size_per_ready` to `size`.
    pub fn set_max_committed_size_per_ready(&mut self, size: u64)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.max_committed_size_per_ready = size;
    }

    /// Set whether or not `check_quorum`.
    pub fn set_check_quorum(&mut self, check_quorum: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.check_quorum = check_quorum;
    }

    /// Set the maximum limit that applied index can be ahead of persisted index.
    pub fn set_max_apply_unpersisted_log_limit(&mut self, limit: u64)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.raft_log.max_apply_unpersisted_log_limit = limit;
    }
}

impl<T: Storage> RaftCore<T> {
    // send persists state to stable storage and then sends to its mailbox.
    fn send(&mut self, mut m: Message, msgs: &mut Vec<Message>)
        ensures *self == *old(self),
    {
        debug!(
            self.logger,
            "Sending from {from} to {to}",
            from = self.id,
            to = m.to;
            "msg" => ?m,
        );
        if m.from == INVALID_ID {
            m.from = self.id;
        }
        if m.get_msg_type() == MessageType::MsgRequestVote
            || m.get_msg_type() == MessageType::MsgRequestPreVote
            || m.get_msg_type() == MessageType::MsgRequestVoteResponse
            || m.get_msg_type() == MessageType::MsgRequestPreVoteResponse
        {
            if m.term == 0 {
                // All {pre-,}campaign messages need to have the term set when
                // sending.
                // - MsgVote: m.Term is the term the node is campaigning for,
                //   non-zero as we increment the term when campaigning.
                // - MsgVoteResp: m.Term is the new r.Term if the MsgVote was
                //   granted, non-zero for the same reason MsgVote is
                // - MsgPreVote: m.Term is the term the node will campaign,
                //   non-zero as we use m.Term to indicate the next term we'll be
                //   campaigning for
                // - MsgPreVoteResp: m.Term is the term received in the original
                //   MsgPreVote if the pre-vote was granted, non-zero for the
                //   same reasons MsgPreVote is
                fatal!(
                    self.logger,
                    "term should be set when sending {:?}",
                    m.get_msg_type()
                );
            }
        } else {
            if m.term != 0 {
                fatal!(
                    self.logger,
                    "term should not be set when sending {:?} (was {})",
                    m.get_msg_type(),
                    m.term
                );
            }
            // do not attach term to MsgPropose, MsgReadIndex
            // proposals are a way to forward to the leader and
            // should be treated as local message.
            // MsgReadIndex is also forwarded to leader.
            if m.get_msg_type() != MessageType::MsgPropose
                && m.get_msg_type() != MessageType::MsgReadIndex
            {
                m.term = self.term;
            }
        }
        if m.get_msg_type() == MessageType::MsgRequestVote
            || m.get_msg_type() == MessageType::MsgRequestPreVote
        {
            if self.priority > 0 {
                m.deprecated_priority = self.priority as u64;
            }
            m.priority = self.priority;
        }
        msgs.push(m);
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn prepare_send_snapshot(&mut self, m: &mut Message, pr: &mut Progress, to: u64) -> bool
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(),
    {
        if !pr.recent_active {
            debug!(
                self.logger,
                "ignore sending snapshot to {} since it is not recently active",
                to;
            );
            return false;
        }

        m.set_msg_type(MessageType::MsgSnapshot);
        let snapshot_r = self.raft_log.snapshot(pr.pending_request_snapshot, to);
        if let Err(e) = snapshot_r {
            if e == Error::Store(StorageError::SnapshotTemporarilyUnavailable) {
                debug!(
                    self.logger,
                    "failed to send snapshot to {} because snapshot is temporarily \
                     unavailable",
                    to;
                );
                return false;
            }
            fatal!(self.logger, "unexpected error: {:?}", e);
        }
        let snapshot = snapshot_r.unwrap();
        if snapshot.get_metadata().index == 0 {
            fatal!(self.logger, "need non-empty snapshot");
        }
        let (sindex, sterm) = (snapshot.get_metadata().index, snapshot.get_metadata().term);
        m.set_snapshot(snapshot);
        debug!(
            self.logger,
            "[firstindex: {first_index}, commit: {committed}] sent snapshot[index: {snapshot_index}, term: {snapshot_term}] to {to}",
            first_index = self.raft_log.first_index(),
            committed = self.raft_log.committed,
            snapshot_index = sindex,
            snapshot_term = sterm,
            to = to;
            "progress" => ?pr,
        );
        pr.become_snapshot(sindex);
        debug!(
            self.logger,
            "paused sending replication messages to {}",
            to;
            "progress" => ?pr,
        );
        true
    }

    fn prepare_send_entries(
        &mut self,
        m: &mut Message,
        pr: &mut Progress,
        term: u64,
        ents: Vec<Entry>,
    )
        requires old(pr).wf(), ents.len() > 0 ==> ents@[ents.len() - 1].index < u64::MAX,
        ensures *self == *old(self), pr.wf(),
    {
        m.set_msg_type(MessageType::MsgAppend);
        m.index = pr.next_idx - 1;
        m.log_term = term;
        m.set_entries(ents); // [port, T2] `ents.into()`: already a Vec<Entry>
        m.commit = self.raft_log.committed;
        if !m.entries.is_empty() {
            let last = m.entries.last().unwrap().index;
            pr.update_state(last);
        }
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    // [port, T5] `msgs: &mut [Message]` as `&mut Vec<Message>` (the caller's type; no `&mut` slice coercion in Verus)
    fn try_batching(
        &mut self,
        to: u64,
        msgs: &mut Vec<Message>,
        pr: &mut Progress,
        ents: &mut Vec<Entry>,
    ) -> (r: bool)
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(), !r ==> *ents == *old(ents),
    {
        // if MsgAppend for the receiver already exists, try_batching
        // will append the entries to the existing MsgAppend
        let mut is_batched = false;
        for msg in msgs {
            if msg.get_msg_type() == MessageType::MsgAppend && msg.to == to {
                if !ents.is_empty() {
                    if !util::is_continuous_ents(msg, ents) {
                        return is_batched;
                    }
                    let mut batched_entries: Vec<_> = msg.take_entries().into();
                    batched_entries.append(ents);
                    msg.set_entries(batched_entries.into());
                    let last_idx = msg.entries.last().unwrap().index;
                    pr.update_state(last_idx);
                }
                msg.commit = self.raft_log.committed;
                is_batched = true;
                break;
            }
        }
        is_batched
    }

    /// Sends an append RPC with new entries (if any) and the current commit index to the given
    /// peer.
    fn send_append(&mut self, to: u64, pr: &mut Progress, msgs: &mut Vec<Message>)
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(),
    {
        self.maybe_send_append(to, pr, true, msgs);
    }

    // [port, A2] termination of the send loop is not proved (it stops when the
    // follower's window is full or the log is exhausted; raft-rs relies on the same)
    #[verifier::exec_allows_no_decreases_clause]
    fn send_append_aggressively(&mut self, to: u64, pr: &mut Progress, msgs: &mut Vec<Message>)
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(),
    {
        // If we have more entries to send, send as many messages as we
        // can (without sending empty messages for the commit index)
        while self.maybe_send_append(to, pr, false, msgs)
            invariant self.wf(), pr.wf(), *self == *old(self),
        {}
    }

    /// Sends an append RPC with new entries to the given peer,
    /// if necessary. Returns true if a message was sent. The allow_empty
    /// argument controls whether messages with no entries will be sent
    /// ("empty" messages are useful to convey updated Commit indexes, but
    /// are undesirable when we're sending multiple messages in a batch).
    fn maybe_send_append(
        &mut self,
        to: u64,
        pr: &mut Progress,
        allow_empty: bool,
        msgs: &mut Vec<Message>,
    ) -> bool
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(),
    {
        if pr.is_paused() {
            trace!(
                self.logger,
                "Skipping sending to {to}, it's paused",
                to = to;
                "progress" => ?pr,
            );
            return false;
        }
        let mut m = Message::default();
        m.to = to;
        if pr.pending_request_snapshot != INVALID_INDEX {
            // Check pending request snapshot first to avoid unnecessary loading entries.
            if !self.prepare_send_snapshot(&mut m, pr, to) {
                return false;
            }
        } else {
            let ents = self.raft_log.entries(
                pr.next_idx,
                self.max_msg_size,
                GetEntriesContext(GetEntriesFor::SendAppend {
                    to,
                    term: self.term,
                    aggressively: !allow_empty,
                }),
            );
            // [port, T3] `ents.as_ref().map_or(true, |e| e.is_empty())` as a match
            if !allow_empty && (match &ents { Ok(e) => e.is_empty(), Err(_) => true }) {
                return false;
            }
            let term = self.raft_log.term(pr.next_idx - 1);
            match (term, ents) {
                (Ok(term), Ok(mut ents)) => {
                    if self.batch_append && self.try_batching(to, msgs, pr, &mut ents) {
                        return true;
                    }
                    self.prepare_send_entries(&mut m, pr, term, ents)
                }
                (_, Err(Error::Store(StorageError::LogTemporarilyUnavailable))) => {
                    // wait for storage to fetch entries asynchronously
                    return false;
                }
                _ => {
                    // send snapshot if we failed to get term or entries.
                    if !self.prepare_send_snapshot(&mut m, pr, to) {
                        return false;
                    }
                }
            }
        }
        self.send(m, msgs);
        true
    }

    // send_heartbeat sends an empty MsgAppend
    fn send_heartbeat(
        &mut self,
        to: u64,
        pr: &Progress,
        ctx: Option<Vec<u8>>,
        msgs: &mut Vec<Message>,
    )
        ensures *self == *old(self),
    {
        // Attach the commit as min(to.matched, self.raft_log.committed).
        // When the leader sends out heartbeat message,
        // the receiver(follower) might not be matched with the leader
        // or it might not have all the committed entries.
        // The leader MUST NOT forward the follower's commit to
        // an unmatched index.
        let mut m = Message::default();
        m.to = to;
        m.set_msg_type(MessageType::MsgHeartbeat);
        let commit = cmp::min(pr.matched, self.raft_log.committed);
        m.commit = commit;
        if let Some(context) = ctx {
            m.context = context.into();
        }
        self.send(m, msgs);
    }
}

impl<T: Storage> Raft<T> {
    /// Get the inflight buffer size.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn inflight_buffers_size(&self) -> usize {
        let mut total_size = 0;
        for (_, pr) in self.prs().iter() {
            total_size += pr.ins.buffer_capacity() * std::mem::size_of::<u64>();
        }
        total_size
    }

    /// Sends an append RPC with new entries (if any) and the current commit index to the given
    /// peer.
    pub fn send_append(&mut self, to: u64)
        requires old(self).wf(), old(self).prs.progress@.contains_key(to),
        ensures self.wf(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
    {
        let pr = self.prs.get_mut(to).unwrap();
        self.r.send_append(to, pr, &mut self.msgs);
        proof { ProgressTracker::lemma_wf_insert(old(self).prs, self.prs, to, self.prs.progress@[to]); }
    }

    pub(super) fn send_append_aggressively(&mut self, to: u64)
        requires old(self).wf(), old(self).prs.progress@.contains_key(to),
        ensures self.wf(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
    {
        let pr = self.prs.get_mut(to).unwrap();
        self.r.send_append_aggressively(to, pr, &mut self.msgs);
        proof { ProgressTracker::lemma_wf_insert(old(self).prs, self.prs, to, self.prs.progress@[to]); }
    }

    /// Sends RPC, with entries to all peers that are not up-to-date
    /// according to the progress recorded in r.prs().
    pub fn bcast_append(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
    {
        let self_id = self.id;
        // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop
        // with `get_mut` (mutable iteration has no vstd model)
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.wf(),
                self.r == old(self).r,
                self.prs.progress@.dom() == old(self).prs.progress@.dom(),
                self.prs.conf == old(self).prs.conf,
                ids@.to_set() == old(self).prs.progress@.dom(),
        {
            let id = ids[k];
            if id != self_id {
                proof { assert(ids@.contains(id)); }
                let ghost prs0 = self.prs;
                let pr = self.prs.get_mut(id).unwrap();
                self.r.send_append(id, pr, &mut self.msgs);
                proof { ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]); }
            }
        }
    }

    /// Broadcasts heartbeats to all the followers if it's leader.
    pub fn ping(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.state == StateRole::Leader {
            self.bcast_heartbeat();
        }
    }

    /// Sends RPC, without entries to all the peers.
    pub fn bcast_heartbeat(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let ctx = self.read_only.last_pending_request_ctx();
        self.bcast_heartbeat_with_ctx(ctx)
    }

    fn bcast_heartbeat_with_ctx(&mut self, ctx: Option<Vec<u8>>)
        requires old(self).wf(),
        ensures self.wf(), self.r == old(self).r, self.prs == old(self).prs,
    {
        let self_id = self.id;
        // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop
        // (read-only here: `send_heartbeat` takes `&Progress`)
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.r == old(self).r,
                self.prs == old(self).prs,
                ids@.to_set() == old(self).prs.progress@.dom(),
        {
            let id = ids[k];
            if id != self_id {
                proof { assert(ids@.contains(id)); }
                let pr = self.prs.get(id).unwrap();
                self.r.send_heartbeat(id, pr, ctx.clone(), &mut self.msgs);
            }
        }
    }

    /// Attempts to advance the commit index. Returns true if the commit index
    /// changed (in which case the caller should call `r.bcast_append`).
    pub fn maybe_commit(&mut self) -> bool
        requires old(self).wf(), old(self).r.state == StateRole::Leader,
        ensures
            self.wf(),
            self.r == (RaftCore { raft_log: self.r.raft_log, ..old(self).r }),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.prs.conf == old(self).prs.conf,
    {
        let mci = self.mut_prs().maximal_committed_index().0;
        if self.r.raft_log.maybe_commit(mci, self.r.term) {
            let (self_id, committed) = (self.id, self.raft_log.committed);
            let ghost prs0 = self.prs;
            self.mut_prs()
                .get_mut(self_id)
                .unwrap()
                .update_committed(committed);
            proof { ProgressTracker::lemma_wf_insert(prs0, self.prs, self_id, self.prs.progress@[self_id]); }
            return true;
        }
        false
    }

    /// Commit that the Raft peer has applied up to the given index.
    ///
    /// Registers the new applied index to the Raft log.
    ///
    /// # Hooks
    ///
    /// * Post: Checks to see if it's time to finalize a Joint Consensus state.
    #[inline]
    pub fn commit_apply(&mut self, applied: u64)
        requires
            old(self).wf(),
            // the automatic joint-config leave appends an entry (confchange gate)
            old(self).prs.conf.auto_leave && old(self).r.state == StateRole::Leader ==> old(self).index_headroom(),
        ensures self.wf(), self.prs.conf == old(self).prs.conf,
    {
        self.commit_apply_internal(applied, false)
    }

    /// Commit that the Raft peer has applied up to the given index.
    ///
    /// Registers the new applied index to the Raft log.
    /// if `skip_check` is true, will skip the applied_index check, this is only
    /// used at initialization.
    ///
    /// # Hooks
    ///
    /// * Post: Checks to see if it's time to finalize a Joint Consensus state.
    fn commit_apply_internal(&mut self, applied: u64, skip_check: bool)
        requires
            old(self).wf(),
            old(self).prs.conf.auto_leave && old(self).r.state == StateRole::Leader ==> old(self).index_headroom(),
            skip_check ==> applied < u64::MAX,
        ensures self.wf(), self.prs.conf == old(self).prs.conf,
    {
        let old_applied = self.raft_log.applied;
        if !skip_check {
            #[allow(deprecated)]
            self.r.raft_log.applied_to(applied);
        } else {
            // skip applied_index check at initialization.
            assert!(applied > 0);
            self.r.raft_log.applied_to_unchecked(applied);
        }

        // TODO: it may never auto_leave if leader steps down before enter joint is applied.
        if self.prs.conf().auto_leave
            && old_applied <= self.pending_conf_index
            && applied >= self.pending_conf_index
            && self.state == StateRole::Leader
        {
            // If the current (and most recent, at least for this leader's term)
            // configuration should be auto-left, initiate that now. We use a
            // nil Data which unmarshals into an empty ConfChangeV2 and has the
            // benefit that appendEntry can never refuse it based on its size
            // (which registers as zero).
            let mut entry = Entry::default();
            entry.set_entry_type(EntryType::EntryConfChangeV2);

            // append_entry will never refuse an empty
            if !self.append_entry(&mut vec![entry]) { // [port, T5] `&mut [entry]` as a Vec
                panic!("appending an empty EntryConfChangeV2 should never be dropped")
            }
            self.r.pending_conf_index = self.raft_log.last_index();
            info!(self.logger, "initiating automatic transition out of joint configuration"; "config" => ?self.prs.conf());
        }
    }

    /// Resets the current node to a given term.
    pub fn reset(&mut self, term: u64)
        requires old(self).wf(), term < u64::MAX,
        ensures
            self.wf(),
            self.r.term == term,
            self.r == (RaftCore {
                term: self.r.term, vote: self.r.vote, leader_id: self.r.leader_id,
                randomized_election_timeout: self.r.randomized_election_timeout,
                election_elapsed: 0, heartbeat_elapsed: 0, lead_transferee: None,
                pending_conf_index: 0, read_only: self.r.read_only, pending_request_snapshot: INVALID_INDEX,
                ..old(self).r
            }),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
    {
        if self.term != term {
            self.r.term = term;
            self.r.vote = INVALID_ID;
        }
        self.r.leader_id = INVALID_ID;
        self.reset_randomized_election_timeout();
        self.r.election_elapsed = 0;
        self.r.heartbeat_elapsed = 0;

        self.abort_leader_transfer();

        self.prs.reset_votes();

        self.r.pending_conf_index = 0;
        self.r.read_only = ReadOnly::new(self.read_only.option);
        self.r.pending_request_snapshot = INVALID_INDEX;

        let last_index = self.raft_log.last_index();
        let committed = self.raft_log.committed;
        let persisted = self.raft_log.persisted;
        let self_id = self.id;
        // [port, T3] `for (&id, pr) in self.mut_prs().iter_mut()` as a
        // key-snapshot loop with `get_mut` (mutable iteration has no vstd model)
        let ghost r0 = self.r;
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.wf(),
                self.r == r0,
                self.prs.progress@.dom() == old(self).prs.progress@.dom(),
                ids@.to_set() == old(self).prs.progress@.dom(),
                last_index < u64::MAX,
                persisted < u64::MAX,
        {
            let id = ids[k];
            proof { assert(ids@.contains(id)); }
            let ghost prs0 = self.prs;
            let pr = self.mut_prs().get_mut(id).unwrap();
            pr.reset(last_index + 1);
            if id == self_id {
                pr.matched = persisted;
                pr.committed_index = committed;
            }
            proof { ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]); }
        }
    }

    /// Appends a slice of entries to the log.
    /// The entries are updated to match the current index and term.
    /// Only called by leader currently
    #[must_use]
    // [port, T5] `es: &mut [Entry]` as `&mut Vec<Entry>` (element writes need a Vec)
    pub fn append_entry(&mut self, es: &mut Vec<Entry>) -> bool
        requires old(self).wf(), old(self).r.raft_log.spec_last_index() + 1 + es.len() <= u64::MAX,
        ensures self.wf(), self.r == (RaftCore { raft_log: self.r.raft_log, uncommitted_state: self.r.uncommitted_state, ..old(self).r }), self.prs == old(self).prs,
    {
        if !self.maybe_increase_uncommitted_size(es) {
            return false;
        }

        let li = self.raft_log.last_index();
        // [port, T3] `iter_mut().enumerate()` as an index loop
        for i in 0..es.len()
            invariant
                es.len() == old(es).len(),
                li + 1 + es.len() <= u64::MAX,
                forall|j: int| 0 <= j < i ==> (#[trigger] es@[j]).index == li + 1 + j && es@[j].term == self.r.term,
        {
            es[i].term = self.term;
            es[i].index = li + 1 + i as u64;
        }
        self.r.raft_log.append(es);

        // Not update self's pr.matched until on_persist_entries
        true
    }

    /// Notifies that these raft logs have been persisted.
    pub fn on_persist_entries(&mut self, index: u64, term: u64)
        requires old(self).wf(),
        ensures self.wf(), self.prs.conf == old(self).prs.conf,
    {
        let update = self.r.raft_log.maybe_persist(index, term);
        if update && self.state == StateRole::Leader {
            // Actually, if it is a leader and persisted index is updated, this term
            // must be equal to self.term because the persisted index must be equal to
            // the last index of entries from previous leader when it becomes leader
            // (see the comments in become_leader), namely, the new persisted entries
            // must come from this leader.
            if term != self.term {
                error!(
                    self.logger,
                    "leader's persisted index changed but the term {} is not the same as {}",
                    term,
                    self.term
                );
            }
            let self_id = self.id;
            let ghost prs0 = self.prs;
            let pr = self.mut_prs().get_mut(self_id).unwrap();
            let updated = pr.maybe_update(index); // [port, T3] hoisted out of the `&&` chain (the `&mut` borrow must end before `maybe_commit`)
            proof { ProgressTracker::lemma_wf_insert(prs0, self.prs, self_id, self.prs.progress@[self_id]); }
            if updated && self.maybe_commit() && self.should_bcast_commit() {
                self.bcast_append();
            }
        }
    }

    /// Notifies that the snapshot have been persisted.
    pub fn on_persist_snap(&mut self, index: u64)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { raft_log: self.r.raft_log, ..old(self).r }, ..*old(self) }),
    {
        self.r.raft_log.maybe_persist_snap(index);
    }

    /// Returns true to indicate that there will probably be some readiness need to be handled.
    pub fn tick(&mut self) -> bool
        requires old(self).wf(), old(self).headroom(), !old(self).r.check_quorum,
        ensures self.wf(),
    {
        match self.state {
            StateRole::Follower | StateRole::PreCandidate | StateRole::Candidate => {
                self.tick_election()
            }
            StateRole::Leader => self.tick_heartbeat(),
        }
    }

    // TODO: revoke pub when there is a better way to test.
    /// Run by followers and candidates after self.election_timeout.
    ///
    /// Returns true to indicate that there will probably be some readiness need to be handled.
    pub fn tick_election(&mut self) -> bool
        requires old(self).wf(), old(self).headroom(),
        ensures self.wf(),
    {
        self.r.election_elapsed = self.r.election_elapsed.saturating_add(1); // [port, T3-LO] `+= 1` saturates
        if !self.pass_election_timeout() || !self.promotable {
            return false;
        }

        self.r.election_elapsed = 0;
        let m = new_message(INVALID_ID, MessageType::MsgHup, Some(self.id));
        let _ = self.step(m);
        true
    }

    // tick_heartbeat is run by leaders to send a MsgBeat after self.heartbeat_timeout.
    // Returns true to indicate that there will probably be some readiness need to be handled.
    // [A3] `check_quorum` is off inside the gate (`config_in_gate_spec`):
    // the MsgCheckQuorum self-step, a gated type, is unreachable.
    fn tick_heartbeat(&mut self) -> bool
        requires old(self).wf(), !old(self).r.check_quorum,
        ensures self.wf(),
    {
        self.r.heartbeat_elapsed = self.r.heartbeat_elapsed.saturating_add(1); // [port, T3-LO] `+= 1` saturates
        self.r.election_elapsed = self.r.election_elapsed.saturating_add(1); // [port, T3-LO]

        let mut has_ready = false;
        if self.election_elapsed >= self.election_timeout {
            self.r.election_elapsed = 0;
            if self.check_quorum {
                let m = new_message(INVALID_ID, MessageType::MsgCheckQuorum, Some(self.id));
                has_ready = true;
                let _ = self.step(m);
            }
            if self.state == StateRole::Leader && self.lead_transferee.is_some() {
                self.abort_leader_transfer()
            }
        }

        if self.state != StateRole::Leader {
            return has_ready;
        }

        if self.heartbeat_elapsed >= self.heartbeat_timeout {
            self.r.heartbeat_elapsed = 0;
            has_ready = true;
            let m = new_message(INVALID_ID, MessageType::MsgBeat, Some(self.id));
            let _ = self.step(m);
        }
        has_ready
    }

    /// Converts this node to a follower.
    pub fn become_follower(&mut self, term: u64, leader_id: u64)
        requires old(self).wf(), term < u64::MAX,
        ensures
            self.wf(),
            self.r.state == StateRole::Follower,
            self.r.term == term,
            self.r.id == old(self).r.id,
            self.r.promotable == old(self).r.promotable,
            self.r.raft_log.spec_last_index() == old(self).r.raft_log.spec_last_index(),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
    {
        let pending_request_snapshot = self.pending_request_snapshot;
        self.reset(term);
        self.r.leader_id = leader_id;
        let from_role = self.state;
        self.r.state = StateRole::Follower;
        self.r.pending_request_snapshot = pending_request_snapshot;
        // TODO: In theory, it's better to let the user control this after
        // leadership changes, but because the user only know this info after
        // calling `ready()` but the committed entries is fetched within `ready()`,
        // so we hard code this logic here currently. We may need to remove
        // this hard code when we want to also support apply unpersisted log
        // on follower.
        self.r.raft_log.max_apply_unpersisted_log_limit = 0;
        info!(
            self.logger,
            "became follower at term {term}",
            term = self.term;
            "from_role" => ?from_role,
        );
    }

    // TODO: revoke pub when there is a better way to test.
    /// Converts this node to a candidate
    ///
    /// # Panics
    ///
    /// Panics if a leader already exists.
    pub fn become_candidate(&mut self)
        requires old(self).wf(), old(self).r.term < u64::MAX - 1, old(self).r.promotable,
        ensures self.wf(), self.r.state == StateRole::Candidate, self.r.term == old(self).r.term + 1, self.r.raft_log == old(self).r.raft_log, self.r.promotable, self.r.id == old(self).r.id,
    {
        assert_ne!(
            self.state,
            StateRole::Leader,
            "invalid transition [leader -> candidate]"
        );
        let term = self.term + 1;
        self.reset(term);
        let id = self.id;
        self.r.vote = id;
        self.r.state = StateRole::Candidate;
        info!(
            self.logger,
            "became candidate at term {term}",
            term = self.term;
        );
    }

    /// Converts this node to a pre-candidate
    ///
    /// # Panics
    ///
    /// Panics if a leader already exists.
    pub fn become_pre_candidate(&mut self)
        requires old(self).wf(), old(self).r.promotable,
        ensures self.wf(), self.r.state == StateRole::PreCandidate, self.r.term == old(self).r.term, self.r.raft_log == old(self).r.raft_log, self.r.promotable, self.r.id == old(self).r.id,
    {
        assert_ne!(
            self.state,
            StateRole::Leader,
            "invalid transition [leader -> pre-candidate]"
        );
        // Becoming a pre-candidate changes our state.
        // but doesn't change anything else. In particular it does not increase
        // self.term or change self.vote.
        self.r.state = StateRole::PreCandidate;
        self.prs.reset_votes();
        // If a network partition happens, and leader is in minority partition,
        // it will step down, and become follower without notifying others.
        self.r.leader_id = INVALID_ID;
        info!(
            self.logger,
            "became pre-candidate at term {term}",
            term = self.term;
        );
    }

    // TODO: revoke pub when there is a better way to test.
    /// Makes this raft the leader.
    ///
    /// # Panics
    ///
    /// Panics if this is a follower node.
    pub fn become_leader(&mut self)
        requires old(self).wf(), old(self).index_headroom(),
        ensures self.wf(), self.r.state == StateRole::Leader,
    {
        trace!(self.logger, "ENTER become_leader");
        assert_ne!(
            self.state,
            StateRole::Follower,
            "invalid transition [follower -> leader]"
        );
        let term = self.term;
        self.reset(term);
        self.r.leader_id = self.id;
        self.r.state = StateRole::Leader;

        let last_index = self.raft_log.last_index();
        // If there is only one peer, it becomes leader after campaigning
        // so all logs must be persisted.
        // If not, it becomes leader after sending RequestVote msg.
        // Since all logs must be persisted before sending RequestVote
        // msg and logs can not be changed when it's (pre)candidate, the
        // last index is equal to persisted index when it becomes leader.
        assert_eq!(last_index, self.raft_log.persisted);

        // Update uncommitted state
        self.r.uncommitted_state.uncommitted_size = 0;
        self.r.uncommitted_state.last_log_tail_index = last_index;

        // Followers enter replicate mode when they've been successfully probed
        // (perhaps after having received a snapshot as a result). The leader is
        // trivially in this state. Note that r.reset() has initialized this
        // progress with the last index already.
        let id = self.id;
        self.mut_prs().get_mut(id).unwrap().become_replicate();

        // Conservatively set the pending_conf_index to the last index in the
        // log. There may or may not be a pending config change, but it's
        // safe to delay any future proposals until we commit all our
        // pending log entries, and scanning the entire tail of the log
        // could be expensive.
        self.r.pending_conf_index = last_index;

        // No need to check result because append_entry never refuse entries
        // which size is zero
        if !self.append_entry(&mut vec![Entry::default()]) { // [port, T5] `&mut [..]` as a Vec
            panic!("appending an empty entry should never be dropped")
        }

        info!(
            self.logger,
            "became leader at term {term}",
            term = self.term;
        );
        trace!(self.logger, "EXIT become_leader");
    }

    // Campaign to attempt to become a leader.
    //
    // If prevote is enabled, this is handled as well.
    #[doc(hidden)]
    // [port, T3] byte-string tags are outside the Verus subset: the verified
    // body takes `CampaignType`; this entry point keeps raft-rs's signature.
    #[verifier::external_body]
    pub fn campaign(&mut self, campaign_type: &'static [u8])
        requires old(self).wf(), old(self).headroom(), old(self).r.promotable,
        ensures self.wf(),
    {
        let kind = if campaign_type == CAMPAIGN_PRE_ELECTION {
            CampaignType::PreElection
        } else if campaign_type == CAMPAIGN_TRANSFER {
            CampaignType::Transfer
        } else {
            CampaignType::Election
        };
        self.campaign_kind(kind)
    }

    // [port, A2] `campaign` and `poll` recurse into each other (pre-vote won →
    // real election); the recursion is bounded by the PreCandidate → Candidate
    // transition, which is not expressed as a measure.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn campaign_kind(&mut self, campaign_type: CampaignType)
        requires old(self).wf(), old(self).headroom(), old(self).r.promotable,
        ensures self.wf(),
    {
        let (vote_msg, term) = if campaign_type == CampaignType::PreElection {
            self.become_pre_candidate();
            // Pre-vote RPCs are sent for next term before we've incremented self.term.
            (MessageType::MsgRequestPreVote, self.term + 1)
        } else {
            self.become_candidate();
            (MessageType::MsgRequestVote, self.term)
        };
        let self_id = self.id;
        if VoteResult::Won == self.poll(self_id, vote_msg, true) {
            // We won the election after voting for ourselves (which must mean that
            // this is a single-node cluster).
            return;
        }

        let (commit, commit_term) = self.raft_log.commit_info();
        let mut voters = [0; 7];
        let mut voter_cnt = 0;

        // Only send vote request to voters.
        // [port, T3] `for id in ..ids().iter()` (a Vec in the port) as an index
        // loop; `continue` (unsupported in Verus for-loops) as an if-guard
        let ghost r0 = self.r;
        let ghost prs0 = self.prs;
        let ids = self.prs.conf().voters().ids().iter();
        for k in 0..ids.len()
            invariant self.wf(), self.r == r0, self.prs == prs0, voter_cnt <= 7,
        {
            let id = ids[k];
            if id != self_id {
                if voter_cnt == voters.len() {
                    self.log_broadcast_vote(vote_msg, &voters);
                    voter_cnt = 0;
                }
                voters[voter_cnt] = id;
                voter_cnt += 1;
                let mut m = new_message(id, vote_msg, None);
                m.term = term;
                m.index = self.raft_log.last_index();
                m.log_term = self.raft_log.last_term();
                m.commit = commit;
                m.commit_term = commit_term;
                if campaign_type == CampaignType::Transfer {
                    m.context = campaign_transfer_context();
                }
                self.r.send(m, &mut self.msgs);
            }
        }
        if voter_cnt > 0 {
            self.log_broadcast_vote(vote_msg, &voters[0..voter_cnt]); // [port, T3] `[..n]` as `[0..n]`
        }
    }

    #[inline]
    fn log_broadcast_vote(&self, t: MessageType, ids: &[u64]) {
        info!(
            self.logger,
            "broadcasting vote request";
            "type" => ?t,
            "term" => self.term,
            "log_term" => self.raft_log.last_term(),
            "log_index" => self.raft_log.last_index(),
            "to" => ?ids,
        );
    }

    /// [port, A3] The network-boundary validator: decides `step_pre(m)` from
    /// the message and the node's own state, so that the host never has to
    /// establish it by trust. Every conjunct of `step_pre` is one check here.
    pub fn valid_incoming(&self, m: &Message) -> (r: bool)
        requires self.wf(),
        ensures r ==> self.step_pre(*m),
    {
        if m.term == u64::MAX {
            return false;
        }
        let t = m.get_msg_type();
        if crate::ports::raftrs::raw_node::RawNode::<T>::gated_msg_type(t) {
            return false;
        }
        if matches!(t, MessageType::MsgAppendResponse | MessageType::MsgRequestVoteResponse
            | MessageType::MsgHeartbeatResponse)
            && self.prs.get(m.from).is_none()
        {
            return false;
        }
        let last = self.raft_log.last_index();
        match m.get_msg_type() {
            MessageType::MsgHup =>
                self.term < u64::MAX - 1 && last <= u64::MAX - 2 && self.promotable && m.term < u64::MAX - 1,
            MessageType::MsgTimeoutNow =>
                !self.promotable || (self.term < u64::MAX - 1 && last <= u64::MAX - 2 && m.term < u64::MAX - 1),
            MessageType::MsgAppendResponse =>
                m.index < u64::MAX && m.reject_hint < u64::MAX && (m.reject || m.index <= last),
            MessageType::MsgRequestVoteResponse | MessageType::MsgRequestPreVoteResponse =>
                last <= u64::MAX - 2 && (self.state != StateRole::PreCandidate || self.term < u64::MAX - 1),
            MessageType::MsgPropose =>
                (m.entries.len() as u64) <= u64::MAX - 1 - last,
            MessageType::MsgAppend =>
                append_msg_ok(m) && m.entries.len() <= 1 && (m.index == 0 || m.log_term > 0),
            MessageType::MsgReadIndex => m.entries.len() > 0,
            MessageType::MsgHeartbeatResponse => m.context.len() == 0,
            _ => true,
        }
    }

    /// [port, A3] `step` behind the validator: a message that does not
    /// satisfy `step_pre` is refused with `Error::StepInvalid` instead of
    /// being a precondition the caller has to discharge.
    pub fn step_checked(&mut self, m: Message) -> Result<()>
        requires old(self).wf(),
        ensures self.wf(),
    {
        if !self.valid_incoming(&m) {
            return Err(Error::StepInvalid);
        }
        self.step(m)
    }

    /// Steps the raft along via a message. This should be called everytime your raft receives a
    /// message from a peer.
    pub fn step(&mut self, m: Message) -> Result<()>
        requires old(self).wf(), old(self).step_pre(m),
        ensures self.wf(),
    {
        // Handle the message term, which may result in our stepping down to a follower.
        if m.term == 0 {
            // local message
        } else if m.term > self.term {
            if m.get_msg_type() == MessageType::MsgRequestVote
                || m.get_msg_type() == MessageType::MsgRequestPreVote
            {
                let force = crate::ports::raftrs::shims::bytes_eq(m.context.as_slice(), campaign_transfer_context().as_slice()); // [port, T3] byte-slice `==`
                let in_lease = self.check_quorum
                    && self.leader_id != INVALID_ID
                    && self.election_elapsed < self.election_timeout;
                if !force && in_lease {
                    // if a server receives RequestVote request within the minimum election
                    // timeout of hearing from a current leader, it does not update its term
                    // or grant its vote
                    //
                    // This is included in the 3rd concern for Joint Consensus, where if another
                    // peer is removed from the cluster it may try to hold elections and disrupt
                    // stability.
                    info!(
                        self.logger,
                        "[logterm: {log_term}, index: {log_index}, vote: {vote}] ignored vote from \
                         {from} [logterm: {msg_term}, index: {msg_index}]: lease is not expired",
                        log_term = self.raft_log.last_term(),
                        log_index = self.raft_log.last_index(),
                        vote = self.vote,
                        from = m.from,
                        msg_term = m.log_term,
                        msg_index = m.index;
                        "term" => self.term,
                        "remaining ticks" => self.election_timeout - self.election_elapsed,
                        "msg type" => ?m.get_msg_type(),
                        "leader_id" => self.leader_id,
                    );

                    return Ok(());
                }
            }

            if m.get_msg_type() == MessageType::MsgRequestPreVote
                || (m.get_msg_type() == MessageType::MsgRequestPreVoteResponse && !m.reject)
            {
                // For a pre-vote request:
                // Never change our term in response to a pre-vote request.
                //
                // For a pre-vote response with pre-vote granted:
                // We send pre-vote requests with a term in our future. If the
                // pre-vote is granted, we will increment our term when we get a
                // quorum. If it is not, the term comes from the node that
                // rejected our vote so we should become a follower at the new
                // term.
            } else {
                info!(
                    self.logger,
                    "received a message with higher term from {from}",
                    from = m.from;
                    "term" => self.term,
                    "message_term" => m.term,
                    "msg type" => ?m.get_msg_type(),
                );
                if m.get_msg_type() == MessageType::MsgAppend
                    || m.get_msg_type() == MessageType::MsgHeartbeat
                    || m.get_msg_type() == MessageType::MsgSnapshot
                {
                    self.become_follower(m.term, m.from);
                } else {
                    self.become_follower(m.term, INVALID_ID);
                }
            }
        } else if m.term < self.term {
            if (self.check_quorum || self.pre_vote)
                && (m.get_msg_type() == MessageType::MsgHeartbeat
                    || m.get_msg_type() == MessageType::MsgAppend)
            {
                // We have received messages from a leader at a lower term. It is possible
                // that these messages were simply delayed in the network, but this could
                // also mean that this node has advanced its term number during a network
                // partition, and it is now unable to either win an election or to rejoin
                // the majority on the old term. If checkQuorum is false, this will be
                // handled by incrementing term numbers in response to MsgVote with a higher
                // term, but if checkQuorum is true we may not advance the term on MsgVote and
                // must generate other messages to advance the term. The net result of these
                // two features is to minimize the disruption caused by nodes that have been
                // removed from the cluster's configuration: a removed node will send MsgVotes
                // which will be ignored, but it will not receive MsgApp or MsgHeartbeat, so it
                // will not create disruptive term increases, by notifying leader of this node's
                // activeness.
                // The above comments also true for Pre-Vote
                //
                // When follower gets isolated, it soon starts an election ending
                // up with a higher term than leader, although it won't receive enough
                // votes to win the election. When it regains connectivity, this response
                // with "pb.MsgAppResp" of higher term would force leader to step down.
                // However, this disruption is inevitable to free this stuck node with
                // fresh election. This can be prevented with Pre-Vote phase.
                let to_send = new_message(m.from, MessageType::MsgAppendResponse, None);
                self.r.send(to_send, &mut self.msgs);
            } else if m.get_msg_type() == MessageType::MsgRequestPreVote {
                // Before pre_vote enable, there may be a receiving candidate with higher term,
                // but less log. After update to pre_vote, the cluster may deadlock if
                // we drop messages with a lower term.
                info!(
                    self.logger,
                    "{} [log_term: {}, index: {}, vote: {}] rejected {:?} from {} [log_term: {}, index: {}] at term {}",
                    self.id,
                    self.raft_log.last_term(),
                    self.raft_log.last_index(),
                    self.vote,
                    m.get_msg_type(),
                    m.from,
                    m.log_term,
                    m.index,
                    self.term,
                );

                let mut to_send = new_message(m.from, MessageType::MsgRequestPreVoteResponse, None);
                to_send.term = self.term;
                to_send.reject = true;
                self.r.send(to_send, &mut self.msgs);
            } else {
                // ignore other cases
                info!(
                    self.logger,
                    "ignored a message with lower term from {from}",
                    from = m.from;
                    "term" => self.term,
                    "msg type" => ?m.get_msg_type(),
                    "msg term" => m.term
                );
            }
            return Ok(());
        }

        #[cfg(feature = "failpoints")]
        fail_point!("before_step");

        match m.get_msg_type() {
            MessageType::MsgHup => self.hup(false),
            MessageType::MsgRequestVote | MessageType::MsgRequestPreVote => {
                // We can vote if this is a repeat of a vote we've already cast...
                let can_vote = (self.vote == m.from) ||
                    // ...we haven't voted and we don't think there's a leader yet in this term...
                    (self.vote == INVALID_ID && self.leader_id == INVALID_ID) ||
                    // ...or this is a PreVote for a future term...
                    (m.get_msg_type() == MessageType::MsgRequestPreVote && m.term > self.term);
                // ...and we believe the candidate is up to date.
                if can_vote
                    && self.raft_log.is_up_to_date(m.index, m.log_term)
                    && (m.index > self.raft_log.last_index() || self.priority <= get_priority(&m))
                {
                    // When responding to Msg{Pre,}Vote messages we include the term
                    // from the message, not the local term. To see why consider the
                    // case where a single node was previously partitioned away and
                    // it's local term is now of date. If we include the local term
                    // (recall that for pre-votes we don't update the local term), the
                    // (pre-)campaigning node on the other end will proceed to ignore
                    // the message (it ignores all out of date messages).
                    // The term in the original message and current local term are the
                    // same in the case of regular votes, but different for pre-votes.
                    self.log_vote_approve(&m);
                    let mut to_send =
                        new_message(m.from, vote_resp_msg_type(m.get_msg_type()), None);
                    to_send.reject = false;
                    to_send.term = m.term;
                    self.r.send(to_send, &mut self.msgs);
                    if m.get_msg_type() == MessageType::MsgRequestVote {
                        // Only record real votes.
                        self.r.election_elapsed = 0;
                        self.r.vote = m.from;
                    }
                } else {
                    self.log_vote_reject(&m);
                    let mut to_send =
                        new_message(m.from, vote_resp_msg_type(m.get_msg_type()), None);
                    to_send.reject = true;
                    to_send.term = self.term;
                    let (commit, commit_term) = self.raft_log.commit_info();
                    to_send.commit = commit;
                    to_send.commit_term = commit_term;
                    self.r.send(to_send, &mut self.msgs);
                    self.maybe_commit_by_vote(&m);
                }
            }
            _ => match self.state {
                StateRole::PreCandidate | StateRole::Candidate => self.step_candidate(m)?,
                StateRole::Follower => self.step_follower(m)?,
                StateRole::Leader => self.step_leader(m)?,
            },
        }
        Ok(())
    }

    fn hup(&mut self, transfer_leader: bool)
        requires old(self).wf(), old(self).headroom(), old(self).r.promotable,
        ensures self.wf(),
    {
        if self.state == StateRole::Leader {
            debug!(
                self.logger,
                "ignoring MsgHup because already leader";
            );
            return;
        }

        // Scan all unapplied committed entries to find a config change.
        // Paginate the scan, to avoid a potentially unlimited memory spike.
        //
        // If there is a pending snapshot, its index will be returned by
        // `maybe_first_index`. Note that snapshot updates configuration
        // already, so as long as pending entries don't contain conf change
        // it's safe to start campaign.
        let low = match self.raft_log.unstable.maybe_first_index() {
            Some(idx) => idx,
            None => self.raft_log.applied + 1,
        };
        let high = self.raft_log.committed + 1;
        let ctx = GetEntriesContext(GetEntriesFor::TransferLeader);
        if self.has_unapplied_conf_changes(low, high, ctx) {
            warn!(
                self.logger,
                "cannot campaign at term {} since there are still pending configuration changes to apply", self.term
            );
            return;
        }

        info!(
            self.logger,
            "starting a new election";
            "term" => self.term,
        );
        if transfer_leader {
            self.campaign_kind(CampaignType::Transfer); // [port, T3] enum tag (see `CampaignType`)
        } else if self.pre_vote {
            self.campaign_kind(CampaignType::PreElection);
        } else {
            self.campaign_kind(CampaignType::Election);
        }
    }

    fn has_unapplied_conf_changes(&self, lo: u64, hi: u64, context: GetEntriesContext) -> bool
        requires self.wf(),
    {
        if self.raft_log.applied >= self.raft_log.committed {
            // in fact applied == committed
            return false;
        }
        let mut found = false;
        // Reuse the max_committed_size_per_ready limit because it is used for
        // similar purposes (limiting the read of unapplied committed entries)
        // when raft sends entries via the Ready struct for application.
        // TODO(pavelkalinnikov): find a way to budget memory/bandwidth for this scan
        // outside the raft package.
        let page_size = self.max_committed_size_per_ready;
        // [port, T3] `raft_log.scan(lo, hi, page_size, context, |ents| ..)` with the
        // page loop spelled out (an `FnMut` callback is outside the subset); the
        // callback's `return false` (stop scanning) is the early `return found`,
        // and scan's two error exits are the two `fatal!`s.
        let mut lo = lo;
        while lo < hi
            invariant self.wf(),
            decreases hi - lo,
        {
            let ents = match self.raft_log.slice(lo, hi, page_size, context) {
                Ok(ents) => ents,
                Err(err) => fatal!(
                    self.logger,
                    "error scanning unapplied entries [{}, {}): {:?}",
                    lo,
                    hi,
                    err
                ),
            };
            if ents.is_empty() {
                fatal!(self.logger, "got 0 entries in [{}, {})", lo, hi);
            }
            lo += ents.len() as u64;
            for i in 0..ents.len() {
                let e = &ents[i];
                if e.get_entry_type() == EntryType::EntryConfChange
                    || e.get_entry_type() == EntryType::EntryConfChangeV2
                {
                    found = true;
                    return found;
                }
            }
        }
        found
    }

    fn log_vote_approve(&self, m: &Message) {
        info!(
            self.logger,
            "[logterm: {log_term}, index: {log_index}, vote: {vote}] cast vote for {from} [logterm: {msg_term}, index: {msg_index}] \
             at term {term}",
            log_term = self.raft_log.last_term(),
            log_index = self.raft_log.last_index(),
            vote = self.vote,
            from = m.from,
            msg_term = m.log_term,
            msg_index = m.index,
            term = self.term;
            "msg type" => ?m.get_msg_type(),
        );
    }

    fn log_vote_reject(&self, m: &Message) {
        info!(
            self.logger,
            "[logterm: {log_term}, index: {log_index}, vote: {vote}] rejected vote from {from} [logterm: {msg_term}, index: \
             {msg_index}] at term {term}",
            log_term = self.raft_log.last_term(),
            log_index = self.raft_log.last_index(),
            vote = self.vote,
            from = m.from,
            msg_term = m.log_term,
            msg_index = m.index,
            term = self.term;
            "msg type" => ?m.get_msg_type(),
        );
    }

    fn handle_append_response(&mut self, m: &Message)
        requires old(self).wf(), old(self).r.state == StateRole::Leader, m.index < u64::MAX, m.reject_hint < u64::MAX,
        ensures self.wf(),
    {
        let mut next_probe_index: u64 = m.reject_hint;
        // pull out find_conflict_by_term for immutable borrow
        if m.reject && m.log_term > 0 {
            // If the follower has an uncommitted log tail, we would end up
            // probing one by one until we hit the common prefix.
            //
            // For example, if the leader has:
            //
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 3 3 3 5 5 5 5 5
            //   term (F)   1 1 1 1 2 2
            //
            // Then, after sending an append anchored at (idx=9,term=5) we
            // would receive a RejectHint of 6 and LogTerm of 2. Without the
            // code below, we would try an append at index 6, which would
            // fail again.
            //
            // However, looking only at what the leader knows about its own
            // log and the rejection hint, it is clear that a probe at index
            // 6, 5, 4, 3, and 2 must fail as well:
            //
            // For all of these indexes, the leader's log term is larger than
            // the rejection's log term. If a probe at one of these indexes
            // succeeded, its log term at that index would match the leader's,
            // i.e. 3 or 5 in this example. But the follower already told the
            // leader that it is still at term 2 at index 6, and since the
            // log term only ever goes up (within a log), this is a contradiction.
            //
            // At index 1, however, the leader can draw no such conclusion,
            // as its term 1 is not larger than the term 2 from the
            // follower's rejection. We thus probe at 1, which will succeed
            // in this example. In general, with this approach we probe at
            // most once per term found in the leader's log.
            //
            // There is a similar mechanism on the follower (implemented in
            // handleAppendEntries via a call to findConflictByTerm) that is
            // useful if the follower has a large divergent uncommitted log
            // tail[1], as in this example:
            //
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 3 3 3 3 3 3 3 7
            //   term (F)   1 3 3 4 4 5 5 5 6
            //
            // Naively, the leader would probe at idx=9, receive a rejection
            // revealing the log term of 6 at the follower. Since the leader's
            // term at the previous index is already smaller than 6, the leader-
            // side optimization discussed above is ineffective. The leader thus
            // probes at index 8 and, naively, receives a rejection for the same
            // index and log term 5. Again, the leader optimization does not improve
            // over linear probing as term 5 is above the leader's term 3 for that
            // and many preceding indexes; the leader would have to probe linearly
            // until it would finally hit index 3, where the probe would succeed.
            //
            // Instead, we apply a similar optimization on the follower. When the
            // follower receives the probe at index 8 (log term 3), it concludes
            // that all of the leader's log preceding that index has log terms of
            // 3 or below. The largest index in the follower's log with a log term
            // of 3 or below is index 3. The follower will thus return a rejection
            // for index=3, log term=3 instead. The leader's next probe will then
            // succeed at that index.
            //
            // [1]: more precisely, if the log terms in the large uncommitted
            // tail on the follower are larger than the leader's. At first,
            // it may seem unintuitive that a follower could even have such
            // a large tail, but it can happen:
            //
            // 1. Leader appends (but does not commit) entries 2 and 3, crashes.
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 2 2     [crashes]
            //   term (F)   1
            //   term (F)   1
            //
            // 2. a follower becomes leader and appends entries at term 3.
            //              -----------------
            //   term (x)   1 2 2     [down]
            //   term (F)   1 3 3 3 3
            //   term (F)   1
            //
            // 3. term 3 leader goes down, term 2 leader returns as term 4
            //    leader. It commits the log & entries at term 4.
            //
            //              -----------------
            //   term (L)   1 2 2 2
            //   term (x)   1 3 3 3 3 [down]
            //   term (F)   1
            //              -----------------
            //   term (L)   1 2 2 2 4 4 4
            //   term (F)   1 3 3 3 3 [gets probed]
            //   term (F)   1 2 2 2 4 4 4
            //
            // 4. the leader will now probe the returning follower at index
            //    7, the rejection points it at the end of the follower's log
            //    which is at a higher log term than the actually committed
            //    log.
            next_probe_index = self
                .raft_log
                .find_conflict_by_term(m.reject_hint, m.log_term)
                .0;
        }

        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        pr.recent_active = true;

        // update followers committed index via append response
        pr.update_committed(m.commit);

        if m.reject {
            // RejectHint is the suggested next base entry for appending (i.e.
            // we try to append entry RejectHint+1 next), and LogTerm is the
            // term that the follower has at index RejectHint. Older versions
            // of this library did not populate LogTerm for rejections and it
            // is zero for followers with an empty log.
            //
            // Under normal circumstances, the leader's log is longer than the
            // follower's and the follower's log is a prefix of the leader's
            // (i.e. there is no divergent uncommitted suffix of the log on the
            // follower). In that case, the first probe reveals where the
            // follower's log ends (RejectHint=follower's last index) and the
            // subsequent probe succeeds.
            //
            // However, when networks are partitioned or systems overloaded,
            // large divergent log tails can occur. The naive attempt, probing
            // entry by entry in decreasing order, will be the product of the
            // length of the diverging tails and the network round-trip latency,
            // which can easily result in hours of time spent probing and can
            // even cause outright outages. The probes are thus optimized as
            // described below.
            debug!(
                self.r.logger,
                "received msgAppend rejection";
                "reject_hint_index" => m.reject_hint,
                "reject_hint_term" => m.log_term,
                "from" => m.from,
                "index" => m.index,
            );

            if pr.maybe_decr_to(m.index, next_probe_index, m.request_snapshot) {
                debug!(
                    self.r.logger,
                    "decreased progress of {}",
                    m.from;
                    "progress" => ?pr,
                );
                if pr.state == ProgressState::Replicate {
                    pr.become_probe();
                }
                self.send_append(m.from);
            }
            return;
        }

        let old_paused = pr.is_paused();
        if !pr.maybe_update(m.index) {
            return;
        }

        match pr.state {
            ProgressState::Probe => pr.become_replicate(),
            ProgressState::Snapshot => {
                if pr.is_snapshot_caught_up() {
                    debug!(
                        self.r.logger,
                        "snapshot caught up, resumed sending replication messages to {from}",
                        from = m.from;
                        "progress" => ?pr,
                    );
                    pr.become_probe();
                }
            }
            ProgressState::Replicate => pr.ins.free_to(m.get_index()),
        }

        if self.maybe_commit() {
            if self.should_bcast_commit() {
                self.bcast_append()
            }
        } else if old_paused {
            self.send_append(m.from);
        }

        // We've updated flow control information above, which may
        // allow us to send multiple (size-limited) in-flight messages
        // at once (such as when transitioning from probe to
        // replicate, or when freeTo() covers multiple messages). If
        // we have more entries to send, send as many messages as we
        // can (without sending empty messages for the commit index)
        self.send_append_aggressively(m.from);

        // Transfer leadership is in progress.
        if Some(m.from) == self.r.lead_transferee {
            let last_index = self.r.raft_log.last_index();
            let pr = self.prs.get_mut(m.from).unwrap();
            if pr.matched == last_index {
                info!(
                    self.logger,
                    "sent MsgTimeoutNow to {from} after received MsgAppResp",
                    from = m.from;
                );
                self.send_timeout_now(m.from);
            }
        }
    }

    fn handle_heartbeat_response(&mut self, m: &Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        // Update the node. Drop the value explicitly since we'll check the qourum after.
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        // update followers committed index via heartbeat response
        pr.update_committed(m.commit);
        pr.recent_active = true;
        pr.resume();

        // free one slot for the full inflights window to allow progress.
        if pr.state == ProgressState::Replicate && pr.ins.full() {
            pr.ins.free_first_one();
        }
        // Does it request snapshot?
        if pr.matched < self.r.raft_log.last_index() || pr.pending_request_snapshot != INVALID_INDEX
        {
            self.r.send_append(m.from, pr, &mut self.msgs);
        }

        if self.read_only.option != ReadOnlyOption::Safe || m.context.is_empty() {
            return;
        }

        // [port, T3] the guard's borrow bound to a local (the match-guard form loses `wf` in Verus)
        let quorum_acked = match self.r.read_only.recv_ack(m.from, m.context.as_slice()) {
            Some(acks) => self.prs.has_quorum(acks),
            None => false,
        };
        if !quorum_acked {
            return;
        }

        // [port, T3] `for rs in <Vec>` as an index loop (the request is cloned out instead of moved)
        let rss = self.r.read_only.advance(m.context.as_slice(), &self.r.logger);
        for k in 0..rss.len()
            invariant self.wf(),
        {
            let rs = &rss[k];
            if let Some(m) = self.handle_ready_read_index(rs.req.clone(), rs.index) {
                self.r.send(m, &mut self.msgs);
            }
        }
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn handle_transfer_leader(&mut self, m: &Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.prs().get(m.from).is_none() {
            debug!(
                self.logger,
                "no progress available for {}",
                m.from;
            );
            return;
        }

        let from = m.from;
        if self.prs.conf().learners.contains(&from) {
            debug!(
                self.logger,
                "ignored transferring leadership";
                "to" => from,
            );
            return;
        }
        let lead_transferee = from;
        if let Some(last_lead_transferee) = self.lead_transferee {
            if last_lead_transferee == lead_transferee {
                info!(
                    self.logger,
                    "[term {term}] transfer leadership to {lead_transferee} is in progress, ignores request \
                     to same node {lead_transferee}",
                    term = self.term,
                    lead_transferee = lead_transferee;
                );
                return;
            }
            self.abort_leader_transfer();
            info!(
                self.logger,
                "[term {term}] abort previous transferring leadership to {last_lead_transferee}",
                term = self.term,
                last_lead_transferee = last_lead_transferee;
            );
        }
        if lead_transferee == self.id {
            debug!(
                self.logger,
                "already leader; ignored transferring leadership to self";
            );
            return;
        }
        // Transfer leadership to third party.
        info!(
            self.logger,
            "[term {term}] starts to transfer leadership to {lead_transferee}",
            term = self.term,
            lead_transferee = lead_transferee;
        );
        // Transfer leadership should be finished in one electionTimeout
        // so reset r.electionElapsed.
        self.r.election_elapsed = 0;
        self.r.lead_transferee = Some(lead_transferee);
        let pr = self.prs.get_mut(from).unwrap();
        if pr.matched == self.r.raft_log.last_index() {
            self.send_timeout_now(lead_transferee);
            info!(
                self.logger,
                "sends MsgTimeoutNow to {lead_transferee} immediately as {lead_transferee} already has up-to-date log",
                lead_transferee = lead_transferee;
            );
        } else {
            self.r.send_append(lead_transferee, pr, &mut self.msgs);
        }
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn handle_snapshot_status(&mut self, m: &Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        if pr.state != ProgressState::Snapshot {
            return;
        }
        if m.reject {
            pr.snapshot_failure();
            pr.become_probe();
            debug!(
                self.r.logger,
                "snapshot failed, resumed sending replication messages to {from}",
                from = m.from;
                "progress" => ?pr,
            );
        } else {
            pr.become_probe();
            debug!(
                self.r.logger,
                "snapshot succeeded, resumed sending replication messages to {from}",
                from = m.from;
                "progress" => ?pr,
            );
        }
        // If snapshot finish, wait for the msgAppResp from the remote node before sending
        // out the next msgAppend.
        // If snapshot failure, wait for a heartbeat interval before next try
        pr.pause();
        pr.pending_request_snapshot = INVALID_INDEX;
    }

    fn handle_unreachable(&mut self, m: &Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        // During optimistic replication, if the remote becomes unreachable,
        // there is huge probability that a MsgAppend is lost.
        if pr.state == ProgressState::Replicate {
            pr.become_probe();
        }
        debug!(
            self.r.logger,
            "failed to send message to {from} because it is unreachable",
            from = m.from;
            "progress" => ?pr,
        );
    }

    fn step_leader(&mut self, mut m: Message) -> Result<()>
        requires old(self).wf(), old(self).step_pre(m), old(self).r.state == StateRole::Leader,
        ensures self.wf(),
    {
        // These message types do not require any progress for m.From.
        match m.get_msg_type() {
            MessageType::MsgBeat => {
                self.bcast_heartbeat();
                return Ok(());
            }
            MessageType::MsgCheckQuorum => {
                if !self.check_quorum_active() {
                    warn!(
                        self.logger,
                        "stepped down to follower since quorum is not active";
                    );
                    let term = self.term;
                    self.become_follower(term, INVALID_ID);
                }
                return Ok(());
            }
            MessageType::MsgPropose => {
                if m.entries.is_empty() {
                    fatal!(self.logger, "stepped empty MsgProp");
                }
                if !self.prs.progress().contains_key(&self.id) {
                    // If we are not currently a member of the range (i.e. this node
                    // was removed from the configuration while serving as leader),
                    // drop any new proposals.
                    return Err(Error::ProposalDropped);
                }
                if self.lead_transferee.is_some() {
                    debug!(
                        self.logger,
                        "[term {term}] transfer leadership to {lead_transferee} is in progress; dropping \
                         proposal",
                        term = self.term,
                        lead_transferee = self.lead_transferee.unwrap();
                    );
                    return Err(Error::ProposalDropped);
                }

                // [port, A2 gate] the loop moved verbatim into `check_conf_change_proposals`
                // (confchange is a permanent gate: parsing and `confchange::joint` are external)
                self.check_conf_change_proposals(&mut m)?;
                if !self.append_entry(m.mut_entries()) {
                    // return ProposalDropped when uncommitted size limit is reached
                    debug!(
                        self.logger,
                        "entries are dropped due to overlimit of max uncommitted size, uncommitted_size: {}",
                        self.uncommitted_size()
                    );
                    return Err(Error::ProposalDropped);
                }
                self.bcast_append();
                return Ok(());
            }
            MessageType::MsgReadIndex => {
                if !self.commit_to_current_term() {
                    // Reject read only request when this leader has not committed any log entry
                    // in its term.
                    info!(
                        self.logger,
                        "leader has not yet committed in its term; dropping read index msg",
                    );
                    return Ok(());
                }

                if self.prs().is_singleton() {
                    let read_index = self.raft_log.committed;
                    if let Some(m) = self.handle_ready_read_index(m, read_index) {
                        self.r.send(m, &mut self.msgs);
                    }
                    return Ok(());
                }

                // thinking: use an internally defined context instead of the user given context.
                // We can express this in terms of the term and index instead of
                // a user-supplied value.
                // This would allow multiple reads to piggyback on the same message.
                match self.read_only.option {
                    ReadOnlyOption::Safe => {
                        let ctx = (*m.entries[0].data).clone(); // [port, T3] `.to_vec()` (unspecified) as the Vec clone it is
                        self.r
                            .read_only
                            .add_request(self.r.raft_log.committed, m, self.r.id);
                        self.bcast_heartbeat_with_ctx(Some(ctx));
                    }
                    ReadOnlyOption::LeaseBased => {
                        let read_index = self.raft_log.committed;
                        if let Some(m) = self.handle_ready_read_index(m, read_index) {
                            self.r.send(m, &mut self.msgs);
                        }
                    }
                }
                return Ok(());
            }
            _ => {}
        }

        match m.get_msg_type() {
            MessageType::MsgAppendResponse => {
                self.handle_append_response(&m);
            }
            MessageType::MsgHeartbeatResponse => {
                self.handle_heartbeat_response(&m);
            }
            MessageType::MsgSnapStatus => {
                self.handle_snapshot_status(&m);
            }
            MessageType::MsgUnreachable => {
                self.handle_unreachable(&m);
            }
            MessageType::MsgTransferLeader => {
                self.handle_transfer_leader(&m);
            }
            _ => {
                if self.prs().get(m.from).is_none() {
                    debug!(
                        self.logger,
                        "no progress available for {}",
                        m.from;
                    );
                }
            }
        }

        Ok(())
    }

    /// [port, A2 gate] The conf-change inspection of a proposal, verbatim from
    /// `step_leader`'s MsgPropose arm (confchange is a permanent gate: the
    /// parsing and `confchange::joint` live outside the verified region).
    /// Trusted contract: only `pending_conf_index` and the entries' payload
    /// change, and the entry count is kept.
    #[verifier::external_body]
    fn check_conf_change_proposals(&mut self, m: &mut Message) -> Result<()>
        requires old(self).wf(),
        ensures
            *self == (Raft { r: RaftCore { pending_conf_index: self.r.pending_conf_index, ..old(self).r }, ..*old(self) }),
            m.entries.len() == old(m).entries.len(),
    {
                for (i, e) in m.mut_entries().iter_mut().enumerate() {
                    let mut cc;
                    if e.get_entry_type() == EntryType::EntryConfChange {
                        let mut cc_v1 = ConfChange::default();
                        if let Err(e) = cc_v1.merge_from_bytes(e.get_data()) {
                            error!(self.logger, "invalid confchange"; "error" => ?e);
                            return Err(Error::ProposalDropped);
                        }
                        cc = cc_v1.into_v2();
                    } else if e.get_entry_type() == EntryType::EntryConfChangeV2 {
                        cc = ConfChangeV2::default();
                        if let Err(e) = cc.merge_from_bytes(e.get_data()) {
                            error!(self.logger, "invalid confchangev2"; "error" => ?e);
                            return Err(Error::ProposalDropped);
                        }
                    } else {
                        continue;
                    }

                    let reason = if self.has_pending_conf() {
                        "possible unapplied conf change"
                    } else {
                        let already_joint = confchange::joint(self.prs.conf());
                        let want_leave = cc.changes.is_empty();
                        if already_joint && !want_leave {
                            "must transition out of joint config first"
                        } else if !already_joint && want_leave {
                            "not in joint state; refusing empty conf change"
                        } else {
                            ""
                        }
                    };

                    if reason.is_empty() {
                        self.r.pending_conf_index = self.raft_log.last_index() + i as u64 + 1;
                    } else {
                        info!(
                            self.logger,
                            "ignoring conf change";
                            "conf change" => ?cc,
                            "reason" => reason,
                            "config" => ?self.prs.conf(),
                            "index" => self.pending_conf_index,
                            "applied" => self.raft_log.applied,
                        );
                        *e = Entry::default();
                        e.set_entry_type(EntryType::EntryNormal);
                    }
                }
        Ok(())
    }

    /// Commits the logs using commit info in vote message.
    fn maybe_commit_by_vote(&mut self, m: &Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        if m.commit == 0 || m.commit_term == 0 {
            return;
        }
        let last_commit = self.raft_log.committed;
        if m.commit <= last_commit || self.state == StateRole::Leader {
            return;
        }
        if !self.r.raft_log.maybe_commit(m.commit, m.commit_term) {
            return;
        }

        let log = &self.r.raft_log; // [port, T3] `&mut` → `&`: the borrow only feeds the (no-op) log line
        info!(self.r.logger, "[commit: {}, lastindex: {}, lastterm: {}] fast-forwarded commit to vote request [index: {}, term: {}]",
                log.committed, log.last_index(), log.last_term(), m.commit, m.commit_term);

        if self.state != StateRole::Candidate && self.state != StateRole::PreCandidate {
            return;
        }

        // Scan all unapplied committed entries to find a config change.
        // Paginate the scan, to avoid a potentially unlimited memory spike.
        let low = last_commit + 1;
        let high = self.raft_log.committed + 1;
        let ctx = GetEntriesContext(GetEntriesFor::CommitByVote);
        if self.has_unapplied_conf_changes(low, high, ctx) {
            // The candidate doesn't have to step down in theory, here just for best
            // safety as we assume quorum won't change during election.
            let term = self.term;
            self.become_follower(term, INVALID_ID);
        }
    }

    #[verifier::exec_allows_no_decreases_clause] // see `campaign_kind`
    fn poll(&mut self, from: u64, t: MessageType, vote: bool) -> VoteResult
        requires
            old(self).wf(),
            old(self).index_headroom(),
            old(self).r.state != StateRole::Follower,
            old(self).r.state == StateRole::PreCandidate ==> old(self).r.term < u64::MAX - 1,
        ensures self.wf(),
    {
        self.prs.record_vote(from, vote);
        let (gr, rj, res) = self.prs.tally_votes();
        // Unlike etcd, we log when necessary.
        if from != self.id {
            info!(
                self.logger,
                "received votes response";
                "vote" => vote,
                "from" => from,
                "rejections" => rj,
                "approvals" => gr,
                "type" => ?t,
                "term" => self.term,
            );
        }

        match res {
            VoteResult::Won => {
                if self.state == StateRole::PreCandidate {
                    self.campaign_kind(CampaignType::Election); // [port, T3] enum tag
                } else {
                    self.become_leader();
                    self.bcast_append();
                }
            }
            VoteResult::Lost => {
                // pb.MsgPreVoteResp contains future term of pre-candidate
                // m.term > self.term; reuse self.term
                let term = self.term;
                self.become_follower(term, INVALID_ID);
            }
            VoteResult::Pending => (),
        }
        res
    }

    // step_candidate is shared by state Candidate and PreCandidate; the difference is
    // whether they respond to MsgRequestVote or MsgRequestPreVote.
    fn step_candidate(&mut self, m: Message) -> Result<()>
        requires old(self).wf(), old(self).step_pre(m), old(self).r.state == StateRole::Candidate || old(self).r.state == StateRole::PreCandidate,
        ensures self.wf(),
    {
        match m.get_msg_type() {
            MessageType::MsgPropose => {
                info!(
                    self.logger,
                    "no leader at term {term}; dropping proposal",
                    term = self.term;
                );
                return Err(Error::ProposalDropped);
            }
            MessageType::MsgAppend => {
                debug_assert_eq!(self.term, m.term);
                self.become_follower(m.term, m.from);
                self.handle_append_entries(&m);
            }
            MessageType::MsgHeartbeat => {
                debug_assert_eq!(self.term, m.term);
                self.become_follower(m.term, m.from);
                self.handle_heartbeat(m);
            }
            MessageType::MsgSnapshot => {
                debug_assert_eq!(self.term, m.term);
                self.become_follower(m.term, m.from);
                self.handle_snapshot(m);
            }
            MessageType::MsgRequestPreVoteResponse | MessageType::MsgRequestVoteResponse => {
                // Only handle vote responses corresponding to our candidacy (while in
                // state Candidate, we may get stale MsgPreVoteResp messages in this term from
                // our pre-candidate state).
                if (self.state == StateRole::PreCandidate
                    && m.get_msg_type() != MessageType::MsgRequestPreVoteResponse)
                    || (self.state == StateRole::Candidate
                        && m.get_msg_type() != MessageType::MsgRequestVoteResponse)
                {
                    return Ok(());
                }

                self.poll(m.from, m.get_msg_type(), !m.reject);
                self.maybe_commit_by_vote(&m);
            }
            MessageType::MsgTimeoutNow => debug!(
                self.logger,
                "{term} ignored MsgTimeoutNow from {from}",
                term = self.term,
                from = m.from;
                "state" => ?self.state,
            ),
            MessageType::MsgReadIndex => info!(
                self.logger,
                "no leader at term {term}; dropping read index msg",
                term = self.term;
            ),
            _ => {}
        }
        Ok(())
    }

    fn step_follower(&mut self, mut m: Message) -> Result<()>
        requires old(self).wf(), old(self).step_pre(m), old(self).r.state == StateRole::Follower,
        ensures self.wf(),
    {
        match m.get_msg_type() {
            MessageType::MsgPropose => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping proposal",
                        term = self.term;
                    );
                    return Err(Error::ProposalDropped);
                } else if self.disable_proposal_forwarding {
                    info!(
                        self.logger,
                        "{from} not forwarding to leader {to} at term {term}; dropping proposal",
                        from = self.id,
                        to = self.leader_id,
                        term = self.term;
                    );
                    return Err(Error::ProposalDropped);
                }
                m.to = self.leader_id;
                self.r.send(m, &mut self.msgs);
            }
            MessageType::MsgAppend => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                self.handle_append_entries(&m);
            }
            MessageType::MsgHeartbeat => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                self.handle_heartbeat(m);
            }
            MessageType::MsgSnapshot => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                self.handle_snapshot(m);
            }
            MessageType::MsgTransferLeader => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping leader transfer msg",
                        term = self.term;
                    );
                    return Ok(());
                }
                m.to = self.leader_id;
                self.r.send(m, &mut self.msgs);
            }
            MessageType::MsgTimeoutNow => {
                if self.promotable {
                    info!(
                        self.logger,
                        "[term {term}] received MsgTimeoutNow from {from} and starts an election to \
                         get leadership.",
                        term = self.term,
                        from = m.from;
                    );
                    // Leadership transfers never use pre-vote even if self.pre_vote is true; we
                    // know we are not recovering from a partition so there is no need for the
                    // extra round trip.
                    self.hup(true);
                } else {
                    info!(
                        self.logger,
                        "received MsgTimeoutNow from {} but is not promotable",
                        m.from;
                    );
                }
            }
            MessageType::MsgReadIndex => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping read index msg",
                        term = self.term;
                    );
                    return Ok(());
                }
                m.to = self.leader_id;
                self.r.send(m, &mut self.msgs);
            }
            MessageType::MsgReadIndexResp => {
                if m.entries.len() != 1 {
                    error!(
                        self.logger,
                        "invalid format of MsgReadIndexResp from {}",
                        m.from;
                        "entries count" => m.entries.len(),
                    );
                    return Ok(());
                }
                let mut ents = m.take_entries(); // [port, T3] the temporary is bound to a local (no `&mut` into an rvalue in Verus)
                let rs = ReadState {
                    index: m.index,
                    request_ctx: (*ents[0].take_data()).clone(), // [port, T3] `.to_vec()` (unspecified) as the Vec clone it is
                };
                self.r.read_states.push(rs);
                // `index` and `term` in MsgReadIndexResp is the leader's commit index and its current term,
                // the log entry in the leader's commit index will always have the leader's current term,
                // because the leader only handle MsgReadIndex after it has committed log entry in its term.
                self.r.raft_log.maybe_commit(m.index, m.term);
            }
            _ => {}
        }
        Ok(())
    }

    /// Request a snapshot from a leader.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn request_snapshot(&mut self) -> Result<()>
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.state == StateRole::Leader {
            info!(
                self.logger,
                "can not request snapshot on leader; dropping request snapshot";
            );
        } else if self.leader_id == INVALID_ID {
            info!(
                self.logger,
                "no leader; dropping request snapshot";
                "term" => self.term,
            );
        } else if self.snap().is_some() {
            info!(
                self.logger,
                "there is a pending snapshot; dropping request snapshot";
            );
        } else if self.pending_request_snapshot != INVALID_INDEX {
            info!(
                self.logger,
                "there is a pending snapshot; dropping request snapshot";
            );
        } else {
            let request_index = self.raft_log.last_index();
            let request_index_term = self.raft_log.term(request_index).unwrap();
            if self.term == request_index_term {
                self.r.pending_request_snapshot = request_index;
                self.send_request_snapshot();
                return Ok(());
            }
            info! {
                self.logger,
                "mismatched term; dropping request snapshot";
                "term" => self.term,
                "last_term" => request_index_term,
            };
        }
        Err(Error::RequestSnapshotDropped)
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a given message, append the entries to the log.
    pub fn handle_append_entries(&mut self, m: &Message)
        requires old(self).wf(), append_msg_wf(*m),
        ensures self.wf(),
    {
        if self.pending_request_snapshot != INVALID_INDEX {
            self.send_request_snapshot();
            return;
        }
        if m.index < self.raft_log.committed {
            debug!(
                self.logger,
                "got message with lower index than committed.";
            );
            let mut to_send = Message::default();
            to_send.set_msg_type(MessageType::MsgAppendResponse);
            to_send.to = m.from;
            to_send.index = self.raft_log.committed;
            to_send.commit = self.raft_log.committed;
            self.r.send(to_send, &mut self.msgs);
            return;
        }

        let mut to_send = Message::default();
        to_send.to = m.from;
        to_send.set_msg_type(MessageType::MsgAppendResponse);

        if let Some((_, last_idx)) = self
            .r.raft_log
            .maybe_append(m.index, m.log_term, m.commit, &m.entries)
        {
            to_send.set_index(last_idx);
        } else {
            debug!(
                self.logger,
                "rejected msgApp [logterm: {msg_log_term}, index: {msg_index}] \
                from {from}",
                msg_log_term = m.log_term,
                msg_index = m.index,
                from = m.from;
                "index" => m.index,
                "logterm" => ?self.raft_log.term(m.index),
            );

            let hint_index = cmp::min(m.index, self.raft_log.last_index());
            let (hint_index, hint_term) =
                self.raft_log.find_conflict_by_term(hint_index, m.log_term);

            if hint_term.is_none() {
                fatal!(
                    self.logger,
                    "term({index}) must be valid",
                    index = hint_index
                )
            }

            to_send.index = m.index;
            to_send.reject = true;
            to_send.reject_hint = hint_index;
            to_send.log_term = hint_term.unwrap();
        }
        to_send.set_commit(self.raft_log.committed);
        self.r.send(to_send, &mut self.msgs);
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a message, commit and send out heartbeat.
    pub fn handle_heartbeat(&mut self, mut m: Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.raft_log.commit_to(m.commit);
        if self.pending_request_snapshot != INVALID_INDEX {
            self.send_request_snapshot();
            return;
        }
        let mut to_send = Message::default();
        to_send.set_msg_type(MessageType::MsgHeartbeatResponse);
        to_send.to = m.from;
        to_send.context = m.take_context();
        to_send.commit = self.raft_log.committed;
        self.r.send(to_send, &mut self.msgs);
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn handle_snapshot(&mut self, mut m: Message)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let metadata = m.get_snapshot().get_metadata();
        let (sindex, sterm) = (metadata.index, metadata.term);
        if self.restore(m.take_snapshot()) {
            info!(
                self.logger,
                "[commit: {commit}, term: {term}] restored snapshot [index: {snapshot_index}, term: {snapshot_term}]",
                term = self.term,
                commit = self.raft_log.committed,
                snapshot_index = sindex,
                snapshot_term = sterm;
            );
            let mut to_send = Message::default();
            to_send.set_msg_type(MessageType::MsgAppendResponse);
            to_send.to = m.from;
            to_send.index = self.raft_log.last_index();
            self.r.send(to_send, &mut self.msgs);
        } else {
            info!(
                self.logger,
                "[commit: {commit}] ignored snapshot [index: {snapshot_index}, term: {snapshot_term}]",
                commit = self.raft_log.committed,
                snapshot_index = sindex,
                snapshot_term = sterm;
            );
            let mut to_send = Message::default();
            to_send.set_msg_type(MessageType::MsgAppendResponse);
            to_send.to = m.from;
            to_send.index = self.raft_log.committed;
            self.r.send(to_send, &mut self.msgs);
        }
    }

    /// Recovers the state machine from a snapshot. It restores the log and the
    /// configuration of state machine.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn restore(&mut self, snap: Snapshot) -> bool
        requires old(self).wf(),
        ensures self.wf(),
    {
        if snap.get_metadata().index < self.raft_log.committed {
            return false;
        }
        if self.state != StateRole::Follower {
            // This is defense-in-depth: if the leader somehow ended up applying a
            // snapshot, it could move into a new term without moving into a
            // follower state. This should never fire, but if it did, we'd have
            // prevented damage by returning early, so log only a loud warning.
            //
            // At the time of writing, the instance is guaranteed to be in follower
            // state when this method is called.
            warn!(self.logger, "non-follower attempted to restore snapshot"; "state" => ?self.state);
            self.become_follower(self.term + 1, INVALID_INDEX);
            return false;
        }

        // More defense-in-depth: throw away snapshot if recipient is not in the
        // config. This shouldn't ever happen (at the time of writing) but lots of
        // code here and there assumes that r.id is in the progress tracker.
        let meta = snap.get_metadata();
        let (snap_index, snap_term) = (meta.index, meta.term);
        let cs = meta.get_conf_state();
        if cs
            .get_voters()
            .iter()
            .chain(cs.get_learners())
            .chain(cs.get_voters_outgoing())
            // `learners_next` doesn't need to be checked. According to the rules, if a peer in
            // `learners_next`, it has to be in `voters_outgoing`.
            .all(|id| *id != self.id)
        {
            warn!(self.logger, "attempted to restore snapshot but it is not in the ConfState"; "conf_state" => ?cs);
            return false;
        }

        // Now go ahead and actually restore.

        if self.pending_request_snapshot == INVALID_INDEX
            && self.raft_log.match_term(meta.index, meta.term)
        {
            info!(
                self.logger,
                "fast-forwarded commit to snapshot";
                "commit" => self.raft_log.committed,
                "last_index" => self.raft_log.last_index(),
                "last_term" => self.raft_log.last_term(),
                "snapshot_index" => snap_index,
                "snapshot_term" => snap_term
            );
            self.r.raft_log.commit_to(meta.index);
            return false;
        }

        self.r.raft_log.restore(snap);
        let cs = self
            .r
            .raft_log
            .pending_snapshot()
            .unwrap()
            .get_metadata()
            .get_conf_state();

        self.prs.clear();
        let last_index = self.raft_log.last_index();
        if let Err(e) = confchange::restore(&mut self.prs, last_index, cs) {
            // This should never happen. Either there's a bug in our config change
            // handling or the client corrupted the conf change.
            fatal!(self.logger, "unable to restore config {:?}: {}", cs, e);
        }
        let new_cs = self.post_conf_change();
        let cs = self
            .r
            .raft_log
            .pending_snapshot()
            .unwrap()
            .get_metadata()
            .get_conf_state();
        if !crate::ports::raftrs::shims::raft_proto::conf_state_eq(cs, &new_cs) {
            fatal!(self.logger, "invalid restore: {:?} != {:?}", cs, new_cs);
        }

        // TODO: this is untested and likely unneeded
        let pr = self.prs.get_mut(self.id).unwrap();
        pr.maybe_update(pr.next_idx - 1);

        self.r.pending_request_snapshot = INVALID_INDEX;

        info!(
            self.logger,
            "restored snapshot";
            "commit" => self.raft_log.committed,
            "last_index" => self.raft_log.last_index(),
            "last_term" => self.raft_log.last_term(),
            "snapshot_index" => snap_index,
            "snapshot_term" => snap_term,
        );

        true
    }

    /// Updates the in-memory state and, when necessary, carries out additional actions
    /// such as reacting to the removal of nodes or changed quorum requirements.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn post_conf_change(&mut self) -> ConfState
        requires old(self).wf(),
        ensures self.wf(),
    {
        info!(self.logger, "switched to configuration"; "config" => ?self.prs.conf());
        // TODO: instead of creating a conf state, validating conf state inside
        // progress tracker is better.
        let cs = self.prs.conf().to_conf_state();
        let is_voter = self.prs.conf().voters.contains(self.id);
        self.r.promotable = is_voter;
        if !is_voter && self.state == StateRole::Leader {
            // This node is leader and was removed or demoted. We prevent demotions
            // at the time writing but hypothetically we handle them the same way as
            // removing the leader: stepping down into the next Term.
            //
            // TODO(tbg): step down (for sanity) and ask follower with largest Match
            // to TimeoutNow (to avoid interruption). This might still drop some
            // proposals but it's better than nothing.
            //
            // TODO(tbg): test this branch. It is untested at the time of writing.
            return cs;
        }

        // The remaining steps only make sense if this node is the leader and there
        // are other nodes.
        if self.state != StateRole::Leader || cs.voters.is_empty() {
            return cs;
        }

        if self.maybe_commit() {
            // If the configuration change means that more entries are committed now,
            // broadcast/append to everyone in the updated config.
            self.bcast_append();
        } else {
            // Otherwise, still probe the newly added replicas; there's no reason to
            // let them wait out a heartbeat interval (or the next incoming proposal).
            let self_id = self.id;
            let core = &mut self.r;
            let msgs = &mut self.msgs;
            self.prs
                .iter_mut()
                .filter(|&(id, _)| *id != self_id)
                .for_each(|(id, pr)| {
                    core.maybe_send_append(*id, pr, false, msgs);
                });
        }

        // The quorum size is now smaller, consider to response some read requests.
        // If there is only one peer, all pending read requests must be responded.
        if let Some(ctx) = self.read_only.last_pending_request_ctx() {
            let prs = &self.prs;
            if self
                .r
                .read_only
                .recv_ack(self.id, &ctx)
                .is_some_and(|acks| prs.has_quorum(acks))
            {
                for rs in self.r.read_only.advance(&ctx, &self.r.logger) {
                    if let Some(m) = self.handle_ready_read_index(rs.req, rs.index) {
                        self.r.send(m, &mut self.msgs);
                    }
                }
            }
        }

        if self
            .lead_transferee
            .is_some_and(|e| !self.prs.conf().voters.contains(e))
        {
            self.abort_leader_transfer();
        }
        cs
    }

    /// Check if there is any pending confchange.
    ///
    /// This method can be false positive.
    #[inline]
    pub fn has_pending_conf(&self) -> bool {
        self.pending_conf_index > self.raft_log.applied
    }

    /// Specifies if the commit should be broadcast.
    pub fn should_bcast_commit(&self) -> bool {
        !self.skip_bcast_commit || self.has_pending_conf()
    }

    /// Indicates whether state machine can be promoted to leader,
    /// which is true when it's a voter and its own id is in progress list.
    pub fn promotable(&self) -> bool {
        self.promotable
    }

    #[doc(hidden)]
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn apply_conf_change(&mut self, cc: &ConfChangeV2) -> Result<ConfState>
        requires old(self).wf(),
        ensures self.wf(),
    {
        let mut changer = Changer::new(&self.prs);
        let (cfg, changes) = if cc.leave_joint() {
            changer.leave_joint()?
        } else if let Some(auto_leave) = cc.enter_joint() {
            changer.enter_joint(auto_leave, &cc.changes)?
        } else {
            changer.simple(&cc.changes)?
        };
        self.prs
            .apply_conf(cfg, changes, self.raft_log.last_index());
        Ok(self.post_conf_change())
    }

    /// Returns a read-only reference to the progress set.
    pub fn prs(&self) -> (out: &ProgressTracker)
        ensures *out == self.prs,
    {
        &self.prs
    }

    /// Returns a mutable reference to the progress set.
    /// [port, A2] modelled like vstd's `vec_index_mut`: the reference starts
    /// at the tracker and the node ends up holding whatever the caller left.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::external_body]
    pub fn mut_prs(&mut self) -> (r: &mut ProgressTracker)
        ensures *r == old(self).prs, *final(self) == (Raft { prs: *final(r), ..*old(self) }),
    {
        &mut self.prs
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a given hardstate, load the state into self.
    pub fn load_state(&mut self, hs: &HardState)
        requires old(self).wf(), hs.term < u64::MAX,
        ensures self.wf(),
    {
        if hs.commit < self.raft_log.committed || hs.commit > self.raft_log.last_index() {
            fatal!(
                self.logger,
                "hs.commit {} is out of range [{}, {}]",
                hs.commit,
                self.raft_log.committed,
                self.raft_log.last_index()
            )
        }
        self.r.raft_log.committed = hs.commit;
        self.r.term = hs.term;
        self.r.vote = hs.vote;
    }

    /// `pass_election_timeout` returns true iff `election_elapsed` is greater
    /// than or equal to the randomized election timeout in
    /// [`election_timeout`, 2 * `election_timeout` - 1].
    pub fn pass_election_timeout(&self) -> bool {
        self.election_elapsed >= self.randomized_election_timeout
    }

    /// Regenerates and stores the election timeout.
    pub fn reset_randomized_election_timeout(&mut self)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { randomized_election_timeout: self.r.randomized_election_timeout, ..old(self).r }, ..*old(self) }),
    {
        let prev_timeout = self.randomized_election_timeout;
        let timeout =
            crate::ports::raftrs::shims::rand::rng().random_range(self.min_election_timeout..self.max_election_timeout);
        debug!(
            self.logger,
            "reset election timeout {prev_timeout} -> {timeout} at {election_elapsed}",
            prev_timeout = prev_timeout,
            timeout = timeout,
            election_elapsed = self.election_elapsed;
        );
        self.r.randomized_election_timeout = timeout;
    }

    // check_quorum_active returns true if the quorum is active from
    // the view of the local raft state machine. Otherwise, it returns
    // false.
    // check_quorum_active also resets all recent_active to false.
    // check_quorum_active can only called by leader.
    fn check_quorum_active(&mut self) -> bool
        requires old(self).wf(),
        ensures self.wf(),
    {
        let self_id = self.id;
        self.mut_prs().quorum_recently_active(self_id)
    }

    /// Issues a message to timeout immediately.
    pub fn send_timeout_now(&mut self, to: u64)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let msg = new_message(to, MessageType::MsgTimeoutNow, None);
        self.r.send(msg, &mut self.msgs);
    }

    /// Stops the transfer of a leader.
    pub fn abort_leader_transfer(&mut self)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { lead_transferee: None, ..old(self).r }, ..*old(self) }),
    {
        self.r.lead_transferee = None;
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn send_request_snapshot(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgAppendResponse);
        m.index = self.raft_log.committed;
        m.reject = true;
        m.reject_hint = self.raft_log.last_index();
        m.to = self.leader_id;
        m.request_snapshot = self.pending_request_snapshot;
        m.log_term = self.raft_log.term(m.reject_hint).unwrap();
        self.r.send(m, &mut self.msgs);
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn handle_ready_read_index(&mut self, mut req: Message, index: u64) -> Option<Message>
        requires old(self).wf(),
        ensures self.wf(),
    {
        if req.from == INVALID_ID || req.from == self.id {
            let rs = ReadState {
                index,
                request_ctx: req.take_entries()[0].take_data().to_vec(),
            };
            self.r.read_states.push(rs);
            return None;
        }
        let mut to_send = Message::default();
        to_send.set_msg_type(MessageType::MsgReadIndexResp);
        to_send.to = req.from;
        to_send.index = index;
        to_send.set_entries(req.take_entries());
        Some(to_send)
    }

    /// Reduce size of 'ents' from uncommitted size.
    pub fn reduce_uncommitted_size(&mut self, ents: &[Entry])
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { uncommitted_state: self.r.uncommitted_state, ..old(self).r }, ..*old(self) }),
    {
        // fast path for non-leader endpoint
        if self.state != StateRole::Leader {
            return;
        }

        if !self.r.uncommitted_state.maybe_reduce_uncommitted_size(ents) {
            // this will make self.uncommitted size not accurate.
            // but in most situation, this behaviour will not cause big problem
            warn!(
                self.r.logger,
                "try to reduce uncommitted size less than 0, first index of pending ents is {}",
                ents[0].get_index()
            );
        }
    }

    /// Increase size of 'ents' to uncommitted size. Return true when size limit
    /// is satisfied. Otherwise return false and uncommitted size remains unchanged.
    /// For raft with no limit(or non-leader raft), it always return true.
    #[inline]
    pub fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> bool
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { uncommitted_state: self.r.uncommitted_state, ..old(self).r }, ..*old(self) }),
    {
        self.r.uncommitted_state.maybe_increase_uncommitted_size(ents)
    }

    /// Return current uncommitted size recorded by uncommitted_state.
    #[inline]
    pub fn uncommitted_size(&self) -> usize {
        self.uncommitted_state.uncommitted_size
    }

    /// A Raft leader allocates a vector with capacity `max_inflight_msgs` for every peer.
    /// It takes a lot of memory if there are too many Raft groups. `maybe_free_inflight_buffers`
    /// is used to free memory if necessary.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn maybe_free_inflight_buffers(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        for (_, pr) in self.mut_prs().iter_mut() {
            pr.ins.maybe_free_buffer();
        }
    }

    /// To adjust `max_inflight_msgs` for the specified peer.
    /// Set to `0` will disable the progress.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn adjust_max_inflight_msgs(&mut self, target: u64, cap: usize)
        requires old(self).wf(),
        ensures self.wf(),
    {
        if let Some(pr) = self.mut_prs().get_mut(target) {
            pr.ins.set_cap(cap);
        }
    }
}
} // verus!

