//! Port of raft-rs `src/read_only.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2016 The etcd Authors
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

use std::collections::VecDeque;

use crate::ports::raftrs::shims::slog::Logger;

use crate::ports::raftrs::eraftpb::Message;
use crate::ports::raftrs::{HashMap, HashSet};

/// Determines the relative safety of and consistency of read only requests.
use vstd::prelude::*;

verus! {

broadcast use crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers; // [port, T7] the hasher's validity axiom

// [port, A2] Only this enum is verified (config.rs needs it); the rest of the
// module is gated (ReadIndex) and stays external. Derived `Default` is
// external to Verus, so it is written out below.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub enum ReadOnlyOption {
    /// Safe guarantees the linearizability of the read only request by
    /// communicating with the quorum. It is the default and suggested option.
    Safe,
    /// LeaseBased ensures linearizability of the read only request by
    /// relying on the leader lease. It can be affected by clock drift.
    /// If the clock drift is unbounded, leader might keep the lease longer than it
    /// should (clock can move backward/pause without any bound). ReadIndex is not safe
    /// in that case.
    LeaseBased,
}

impl Default for ReadOnlyOption {
    fn default() -> (out: ReadOnlyOption)
        ensures out == ReadOnlyOption::Safe,
    {
        ReadOnlyOption::Safe
    }
}

} // verus!

/// ReadState provides state for read only query.
///
/// It's caller's responsibility to send MsgReadIndex first before getting
/// this state from ready. It's also caller's duty to differentiate if this
/// state is what it requests through request_ctx, e.g. given a unique id as
/// request_ctx.
verus! {

// [port, A2] The three types below are fields of RaftCore, so they must be
// Verus types; every ReadIndex method stays external (gated), except `new`,
// which `reset` (verified) calls -- trusted body.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct ReadState {
    /// The index of the read state.
    pub index: u64,
    /// A datagram consisting of context about the request.
    pub request_ctx: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct ReadIndexStatus {
    pub req: Message,
    pub index: u64,
    pub acks: HashSet<u64>,
}

#[derive(Debug, Clone)]
pub struct ReadOnly {
    pub option: ReadOnlyOption,
    pub pending_read_index: HashMap<Vec<u8>, ReadIndexStatus>,
    pub read_index_queue: VecDeque<Vec<u8>>,
}

impl ReadOnly {
    #[verifier::external_body] // gated (ReadIndex); trusted constructor
    pub fn new(option: ReadOnlyOption) -> (out: ReadOnly)
        ensures out.option == option,
    {
        ReadOnly {
            option,
            pending_read_index: HashMap::default(),
            read_index_queue: VecDeque::new(),
        }
    }
}

// [port, A2] gated (ReadIndex) methods: trusted bodies behind Verus-visible
// signatures, so their callers (`bcast_heartbeat`, `step_leader`,
// `handle_heartbeat_response`) verify around them.
impl ReadOnly {

    /// Adds a read only request into readonly struct.
    ///
    /// `index` is the commit index of the raft state machine when it received
    /// the read only request.
    ///
    /// `m` is the original read only request message from the local or remote node.
    #[verifier::external_body] // gated (ReadIndex)
    pub fn add_request(&mut self, index: u64, req: Message, self_id: u64) {
        let ctx = {
            // [port, T2] `Bytes` (Arc<Vec<u8>>) derefs to the slice
            let key: &[u8] = &req.entries[0].data;
            if self.pending_read_index.contains_key(key) {
                return;
            }
            key.to_vec()
        };
        let mut acks = HashSet::<u64>::default();
        acks.insert(self_id);
        let status = ReadIndexStatus { req, index, acks };
        self.pending_read_index.insert(ctx.clone(), status);
        self.read_index_queue.push_back(ctx);
    }

    /// Notifies the ReadOnly struct that the raft state machine received
    /// an acknowledgment of the heartbeat that attached with the read only request
    /// context.
    #[verifier::external_body] // gated (ReadIndex)
    pub fn recv_ack(&mut self, id: u64, ctx: &[u8]) -> Option<&HashSet<u64>> {
        self.pending_read_index.get_mut(ctx).map(|rs| {
            rs.acks.insert(id);
            &rs.acks
        })
    }

    /// Advances the read only request queue kept by the ReadOnly struct.
    /// It dequeues the requests until it finds the read only request that has
    /// the same context as the given `ctx`.
    #[verifier::external_body] // gated (ReadIndex)
    pub fn advance(&mut self, ctx: &[u8], logger: &Logger) -> Vec<ReadIndexStatus> {
        let mut rss = vec![];
        if let Some(i) = self.read_index_queue.iter().position(|x| {
            if !self.pending_read_index.contains_key(x) {
                fatal!(logger, "cannot find correspond read state from pending map");
            }
            *x == ctx
        }) {
            for _ in 0..=i {
                let rs = self.read_index_queue.pop_front().unwrap();
                let status = self.pending_read_index.remove(&rs).unwrap();
                rss.push(status);
            }
        }
        rss
    }

    /// Returns the context of the last pending read only request in ReadOnly struct.
    #[verifier::external_body] // gated (ReadIndex)
    pub fn last_pending_request_ctx(&self) -> Option<Vec<u8>> {
        self.read_index_queue.back().cloned()
    }

    #[inline]
    #[verifier::external_body] // gated (ReadIndex)
    pub fn pending_read_count(&self) -> usize {
        self.read_index_queue.len()
    }
}

} // verus!
