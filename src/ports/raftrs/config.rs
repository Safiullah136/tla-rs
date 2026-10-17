//! Port of raft-rs `src/config.rs` (pinned: third_party/raft-rs.lock).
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

pub use super::read_only::ReadOnlyOption;
use super::util::NO_LIMIT;
use super::{
    errors::{Error, Result},
    INVALID_ID,
};
use vstd::prelude::*;

verus! {

/// Config contains the parameters to start a raft.
#[derive(Clone)]
pub struct Config {
    /// The identity of the local raft. It cannot be 0, and must be unique in the group.
    pub id: u64,

    /// The number of node.tick invocations that must pass between
    /// elections. That is, if a follower does not receive any message from the
    /// leader of current term before ElectionTick has elapsed, it will become
    /// candidate and start an election. election_tick must be greater than
    /// HeartbeatTick. We suggest election_tick = 10 * HeartbeatTick to avoid
    /// unnecessary leader switching
    pub election_tick: usize,

    /// HeartbeatTick is the number of node.tick invocations that must pass between
    /// heartbeats. That is, a leader sends heartbeat messages to maintain its
    /// leadership every heartbeat ticks.
    pub heartbeat_tick: usize,

    /// Applied is the last applied index. It should only be set when restarting
    /// raft. raft will not return entries to the application smaller or equal to Applied.
    /// If Applied is unset when restarting, raft might return previous applied entries.
    /// This is a very application dependent configuration.
    pub applied: u64,

    /// Limit the max size of each append message. Smaller value lowers
    /// the raft recovery cost(initial probing and message lost during normal operation).
    /// On the other side, it might affect the throughput during normal replication.
    /// Note: math.MaxUusize64 for unlimited, 0 for at most one entry per message.
    pub max_size_per_msg: u64,

    /// Limit the max number of in-flight append messages during optimistic
    /// replication phase. The application transportation layer usually has its own sending
    /// buffer over TCP/UDP. Set to avoid overflowing that sending buffer.
    /// TODO: feedback to application to limit the proposal rate?
    pub max_inflight_msgs: usize,

    /// Specify if the leader should check quorum activity. Leader steps down when
    /// quorum is not active for an electionTimeout.
    pub check_quorum: bool,

    /// Enables the Pre-Vote algorithm described in raft thesis section
    /// 9.6. This prevents disruption when a node that has been partitioned away
    /// rejoins the cluster.
    pub pre_vote: bool,

    /// The range of election timeout. In some cases, we hope some nodes has less possibility
    /// to become leader. This configuration ensures that the randomized election_timeout
    /// will always be suit in [min_election_tick, max_election_tick).
    /// If it is 0, then election_tick will be chosen.
    pub min_election_tick: usize,

    /// If it is 0, then 2 * election_tick will be chosen.
    pub max_election_tick: usize,

    /// Choose the linearizability mode or the lease mode to read data. If you don’t care about the read consistency and want a higher read performance, you can use the lease mode.
    ///
    /// Setting this to `LeaseBased` requires `check_quorum = true`.
    pub read_only_option: ReadOnlyOption,

    /// Don't broadcast an empty raft entry to notify follower to commit an entry.
    /// This may make follower wait a longer time to apply an entry. This configuration
    /// May affect proposal forwarding and follower read.
    pub skip_bcast_commit: bool,

    /// Batches every append msg if any append msg already exists
    pub batch_append: bool,

    /// The election priority of this node.
    pub priority: i64,

    /// Specify maximum of uncommitted entry size.
    /// When this limit is reached, all proposals to append new log will be dropped
    pub max_uncommitted_size: u64,

    /// Max size for committed entries in a `Ready`.
    pub max_committed_size_per_ready: u64,

    /// Maximum raft log number that can be applied after commit but before persist.
    /// The default value is 0, which means apply after both commit and persist.
    pub max_apply_unpersisted_log_limit: u64,

    /// If enable, followers will not forward proposal to leader.
    pub disable_proposal_forwarding: bool,
}

// [port, T9] hoisted out of `Default::default` (Verus does not take local consts)
const HEARTBEAT_TICK: usize = 2;

impl Default for Config {
    fn default() -> Self {
        Self {
            id: 0,
            election_tick: HEARTBEAT_TICK * 10,
            heartbeat_tick: HEARTBEAT_TICK,
            applied: 0,
            max_size_per_msg: 0,
            max_inflight_msgs: 256,
            check_quorum: false,
            pre_vote: false,
            min_election_tick: 0,
            max_election_tick: 0,
            read_only_option: ReadOnlyOption::Safe,
            skip_bcast_commit: false,
            batch_append: false,
            priority: 0,
            max_uncommitted_size: NO_LIMIT,
            max_committed_size_per_ready: NO_LIMIT,
            max_apply_unpersisted_log_limit: 0,
            disable_proposal_forwarding: false,
        }
    }
}

impl Config {
    /// Creates a new config.
    pub fn new(id: u64) -> Self {
        Self {
            id,
            ..Self::default()
        }
    }

    /// The minimum number of ticks before an election.
    #[inline]
    pub fn min_election_tick(&self) -> (out: usize)
        ensures out == self.spec_min_election_tick(),
    {
        if self.min_election_tick == 0 {
            self.election_tick
        } else {
            self.min_election_tick
        }
    }

    /// [port, A2] spec twins of the two tick accessors.
    pub open spec fn spec_min_election_tick(&self) -> int {
        if self.min_election_tick == 0 { self.election_tick as int } else { self.min_election_tick as int }
    }

    pub open spec fn spec_max_election_tick(&self) -> int {
        if self.max_election_tick == 0 { 2 * (self.election_tick as int) } else { self.max_election_tick as int }
    }

    /// The maximum number of ticks before an election.
    #[inline]
    pub fn max_election_tick(&self) -> (out: usize)
        requires self.election_tick <= usize::MAX / 2, // `2 * election_tick` (latent overflow in raft-rs)
        ensures out == self.spec_max_election_tick(),
    {
        if self.max_election_tick == 0 {
            2 * self.election_tick
        } else {
            self.max_election_tick
        }
    }

    /// Runs validations against the config.
    /// [port, A2] The checks are stated as the postcondition, which is what `Raft::new`
    /// relies on. [A16] Body verified (trusted until 2026-10-17): the error messages,
    /// built with `format!` (outside the subset), come from `config_error` by code, as
    /// `Changer`'s `cc_error` does ([A13]).
    pub fn validate(&self) -> (r: Result<()>)
        requires self.election_tick <= usize::MAX / 2, // [A16] `max_election_tick` doubles it (raft-rs's latent overflow; `Raft::new` requires it, A11-2)
        ensures r is Ok ==> {
            &&& self.id != INVALID_ID
            &&& self.heartbeat_tick > 0
            &&& self.election_tick > self.heartbeat_tick
            &&& self.spec_min_election_tick() >= self.election_tick
            &&& self.spec_min_election_tick() < self.spec_max_election_tick()
            &&& self.max_inflight_msgs > 0
            &&& (self.read_only_option == ReadOnlyOption::LeaseBased ==> self.check_quorum)
            &&& self.max_uncommitted_size >= self.max_size_per_msg
        },
    {
        if self.id == INVALID_ID {
            return Err(config_error(0, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        if self.heartbeat_tick == 0 {
            return Err(config_error(1, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        if self.election_tick <= self.heartbeat_tick {
            return Err(config_error(2, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        let min_timeout = self.min_election_tick();
        let max_timeout = self.max_election_tick();
        if min_timeout < self.election_tick {
            return Err(config_error(3, min_timeout, self.election_tick)); // [port, T3 A16] the message from `config_error`, by code
        }

        if min_timeout >= max_timeout {
            return Err(config_error(4, min_timeout, max_timeout)); // [port, T3 A16] the message from `config_error`, by code
        }

        if self.max_inflight_msgs == 0 {
            return Err(config_error(5, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        if self.read_only_option == ReadOnlyOption::LeaseBased && !self.check_quorum {
            return Err(config_error(6, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        if self.max_uncommitted_size < self.max_size_per_msg {
            return Err(config_error(7, 0, 0)); // [port, T3 A16] the message from `config_error`, by code
        }

        Ok(())
    }
}

/// [A16] raft-rs's `ConfigInvalid` messages, built outside the verified region (`format!` and
/// `to_owned` are outside what Verus compiles): the texts are the originals, by code, with the
/// two numbers the third and fourth messages print. Nothing is relied on about the value.
// [port, T3 A16] the eight messages of `validate`, moved here verbatim (the trusted helper, as `cc_error`)
#[verifier::external_body]
fn config_error(code: u8, a: usize, b: usize) -> Error {
    Error::ConfigInvalid(match code {
        0 => "invalid node id".to_owned(),
        1 => "heartbeat tick must greater than 0".to_owned(),
        2 => "election tick must be greater than heartbeat tick".to_owned(),
        3 => format!("min election tick {} must not be less than election_tick {}", a, b),
        4 => format!("min election tick {a} should be less than max election tick {b}"),
        5 => "max inflight messages must be greater than 0".to_owned(),
        6 => "read_only_option == LeaseBased requires check_quorum == true".into(),
        _ => "max uncommitted size should greater than max_size_per_msg".to_owned(),
    })
}

} // verus!
