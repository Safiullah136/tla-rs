//! Port of rust-libp2p `protocols/kad/src/query/peers/closest.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

use std::{
    collections::btree_map::{BTreeMap, Entry},
    num::NonZeroUsize,
    time::Duration,
};

use crate::ports::kad::shims::web_time::Instant;

use super::*;
use crate::ports::kad::{
    ALPHA_VALUE, K_VALUE,
    kbucket::{Distance, Key, KeyBytes},
};

pub(crate) mod disjoint;
use crate::ports::kad::kbucket::{axiom_distance_obeys_cmp, axiom_dist_val_injective}; // [port, K2]
use crate::ports::kad::shims::std_specs::abort; // [port, K2]
use crate::ports::kad::shims::web_time::{bounded_dur, instant_add_ok}; // [port, K2]
use vstd::prelude::*; // [port, K2]

verus! { // [port, K2] the waiting counter, the progress counter, the result counter and the timeout

broadcast use { // [port, K2]
    axiom_distance_obeys_cmp, axiom_dist_val_injective,
};

/// A peer iterator for a dynamically changing list of peers, sorted by increasing
/// distance to a chosen target.
#[derive(Debug, Clone)]
pub struct ClosestPeersIter {
    config: ClosestPeersIterConfig,

    /// The target whose distance to any peer determines the position of
    /// the peer in the iterator.
    target: KeyBytes,

    /// The internal iterator state.
    state: State,

    /// The closest peers to the target, ordered by increasing distance.
    closest_peers: BTreeMap<Distance, Peer>,

    /// The number of peers for which the iterator is currently waiting for results.
    num_waiting: usize,
}

/// Configuration for a `ClosestPeersIter`.
#[derive(Debug, Clone)]
pub struct ClosestPeersIterConfig {
    /// Allowed level of parallelism.
    ///
    /// The `α` parameter in the Kademlia paper. The maximum number of peers that
    /// the iterator is allowed to wait for in parallel while iterating towards the closest
    /// nodes to a target. Defaults to `ALPHA_VALUE`.
    pub parallelism: NonZeroUsize,

    /// Number of results (closest peers) to search for.
    ///
    /// The number of closest peers for which the iterator must obtain successful results
    /// in order to finish successfully. Defaults to `K_VALUE`.
    pub num_results: NonZeroUsize,

    /// The timeout for a single peer.
    ///
    /// If a successful result is not reported for a peer within this timeout
    /// window, the iterator considers the peer unresponsive and will not wait for
    /// the peer when evaluating the termination conditions, until and unless a
    /// result is delivered. Defaults to `10` seconds.
    pub peer_timeout: Duration,
}

/// [port, K2] The peers the iterator is waiting for.
spec fn waiting_set(m: Map<Distance, Peer>) -> Set<Distance> {
    m.dom().filter(|d: Distance| m[d].state is Waiting)
}

/// [port, K2] An answer, a failure or a timeout removes a waiting peer from the waiting set.
proof fn lemma_unwaited(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k), m[k].state is Waiting, !(p.state is Waiting),
    ensures
        waiting_set(m).len() >= 1,
        waiting_set(m.insert(k, p)).len() == waiting_set(m).len() - 1,
{
    assert(waiting_set(m).contains(k));
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m).remove(k));
}

/// [port, K2] Contacting a peer adds it to the waiting set.
proof fn lemma_waited(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k), !(m[k].state is Waiting), p.state is Waiting,
    ensures waiting_set(m.insert(k, p)).len() == waiting_set(m).len() + 1,
{
    assert(!waiting_set(m).contains(k));
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m).insert(k));
}

/// [port, K2] A write that keeps a peer waiting or not waiting keeps the waiting set.
proof fn lemma_same_waiting(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k) ==> (m[k].state is Waiting <==> p.state is Waiting),
        !m.contains_key(k) ==> !(p.state is Waiting),
    ensures waiting_set(m.insert(k, p)) == waiting_set(m),
{
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m));
}

impl ClosestPeersIter {
    /// [port, K2] The counters' invariant.
    pub closed spec fn wf(&self) -> bool {
        &&& self.num_waiting == waiting_set(self.closest_peers@).len()
        &&& self.state matches State::Iterating { no_progress } ==> no_progress < self.config.parallelism.get()
        &&& bounded_dur(self.config.peer_timeout)
    }

    // [port, K2, T13-shell] the rest of `with_config` after its generic conversions (the shell is below,
    // outside `verus!`); the `BTreeMap::from_iter` over the mapped keys becomes the same inserts, in
    // order, so that a later duplicate replaces an earlier one, as `from_iter` keeps the last
    pub fn with_config_collected(config: ClosestPeersIterConfig, target: KeyBytes, known: Vec<Key<PeerId>>) -> (r: Self)
        requires bounded_dur(config.peer_timeout), // [port, K2] contract
        ensures r.wf(),
    {
        let mut closest_peers: BTreeMap<Distance, Peer> = BTreeMap::new();
        let mut i: usize = 0;
        while i < known.len()
            invariant
                i <= known@.len(),
                forall|d: Distance| #[trigger] closest_peers@.contains_key(d) ==> !(closest_peers@[d].state is Waiting),
            decreases known@.len() - i,
        {
            let key = known[i];
            let distance = key.distance(&target);
            let state = PeerState::NotContacted;
            proof { lemma_same_waiting(closest_peers@, distance, Peer { key, state }); }
            closest_peers.insert(distance, Peer { key, state });
            i += 1;
        }

        proof { assert(waiting_set(closest_peers@) =~= Set::empty()); } // [port, K2]

        // The iterator initially makes progress by iterating towards the target.
        let state = State::Iterating { no_progress: 0 };

        ClosestPeersIter {
            config,
            target,
            state,
            closest_peers,
            num_waiting: 0,
        }
    }

    /// Callback for delivering the result of a successful request to a peer.
    ///
    /// Delivering results of requests back to the iterator allows the iterator to make
    /// progress. The iterator is said to make progress either when the given
    /// `closer_peers` contain a peer closer to the target than any peer seen so far,
    /// or when the iterator did not yet accumulate `num_results` closest peers and
    /// `closer_peers` contains a new peer, regardless of its distance to the target.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    // [port, K2, T13-shell] the body of `on_success` over the collected `closer_peers` (the generic shell
    // is below, outside `verus!`)
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] the map iterator is unmeasured here
    pub fn on_success_collected(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) -> bool
        requires old(self).wf(), // [port, K2] contract
        ensures self.wf(),
    {
        if let State::Finished = self.state {
            return false;
        }

        let key = Key::from(*peer);
        let distance = key.distance(&self.target);

        // Mark the peer as succeeded.
        // [port, K2, T3] `match self.closest_peers.entry(distance) { Vacant => .., Occupied(mut e) => match
        // e.get().state { .. e.get_mut().state = .. } }` -> the same lookup through `get_mut`
        let ghost before = self.closest_peers@;
        match crate::ports::kad::shims::std_specs::btree_get_mut(&mut self.closest_peers, &distance) { // [port, K2, T9-call]
            None => return false,
            Some(e) => match e.state {
                PeerState::Waiting(..) => {
                    proof { lemma_unwaited(before, distance, Peer { key: e.key, state: PeerState::Succeeded }); }
                    // [port, K2] `debug_assert!` -> `abort` (requires false): the verifier must show it holds
                    if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                    self.num_waiting -= 1;
                    e.state = PeerState::Succeeded;
                }
                PeerState::Unresponsive => {
                    e.state = PeerState::Succeeded;
                    proof { lemma_same_waiting(before, distance, *e); }
                }
                PeerState::NotContacted | PeerState::Failed | PeerState::Succeeded => {
                    proof { assert(self.closest_peers@ == before); }
                    return false
                }
            },
        }

        let mut cur_range = distance;
        let num_results = self.config.num_results.get();
        // furthest_peer is the furthest peer in range among the closest_peers
        // [port, K2, T3] `self.closest_peers.iter().enumerate().nth(num_results - 1).map(|(_, peer)| peer)
        // .or_else(|| self.closest_peers.iter().last())` -> one pass that stops at index `num_results - 1`
        // and otherwise ends at the last entry; the same entry
        let mut furthest_peer: Option<Distance> = None;
        let mut idx: usize = 0;
        let mut entries = self.closest_peers.iter();
        while let Some((dist, _)) = entries.next()
            invariant idx < num_results,
        {
            furthest_peer = Some(*dist);
            if idx == num_results - 1 {
                break;
            }
            idx += 1;
        }
        if let Some(dist) = furthest_peer {
            cur_range = dist;
        }

        // Incorporate the reported closer peers into the iterator.
        //
        // The iterator makes progress if:
        //     1, the iterator did not yet accumulate enough closest peers.
        //   OR
        //     2, any of the new peers is closer to the target than any peer seen so far
        //        (i.e. is the first entry after being incorporated)
        let mut progress = self.closest_peers.len() < self.config.num_results.get();
        // [port, K2, T3] `for peer in closer_peers` (now a `Vec`) -> an index loop
        let mut i: usize = 0;
        while i < closer_peers.len()
            invariant
                i <= closer_peers@.len(),
                self.num_waiting == waiting_set(self.closest_peers@).len(),
                self.state == old(self).state, self.config == old(self).config,
            decreases closer_peers@.len() - i,
        {
            let peer = closer_peers[i];
            let key: Key<PeerId> = peer.into();
            let distance = self.target.distance(&key);
            let peer = Peer {
                key,
                state: PeerState::NotContacted,
            };

            // [port, K2, T3] `match self.closest_peers.entry(distance) { Occupied(_) => false, Vacant(entry) =>
            // { entry.insert(peer); true } }` -> the same test and insert
            let is_first_insert = if self.closest_peers.contains_key(&distance) {
                false
            } else {
                proof { lemma_same_waiting(self.closest_peers@, distance, peer); }
                self.closest_peers.insert(distance, peer);
                true
            };

            progress = (is_first_insert && distance < cur_range) || progress;
            i += 1;
        }

        // Update the iterator state.
        self.state = match self.state {
            State::Iterating { no_progress } => {
                let no_progress = if progress { 0 } else { no_progress + 1 };
                if no_progress >= self.config.parallelism.get() {
                    State::Stalled
                } else {
                    State::Iterating { no_progress }
                }
            }
            State::Stalled => {
                if progress {
                    State::Iterating { no_progress: 0 }
                } else {
                    State::Stalled
                }
            }
            State::Finished => State::Finished,
        };

        true
    }

    /// Callback for informing the iterator about a failed request to a peer.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub fn on_failure(&mut self, peer: &PeerId) -> bool
        requires old(self).wf(), // [port, K2] contract
        ensures self.wf(),
    {
        if let State::Finished = self.state {
            return false;
        }

        let key = Key::from(*peer);
        let distance = key.distance(&self.target);

        // [port, K2, T3] `entry` -> `get_mut`, as in `on_success`
        let ghost before = self.closest_peers@;
        match crate::ports::kad::shims::std_specs::btree_get_mut(&mut self.closest_peers, &distance) { // [port, K2, T9-call]
            None => return false,
            Some(e) => match e.state {
                PeerState::Waiting(_) => {
                    proof { lemma_unwaited(before, distance, Peer { key: e.key, state: PeerState::Failed }); }
                    // [port, K2] `debug_assert!` -> `abort` (requires false)
                    if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                    self.num_waiting -= 1;
                    e.state = PeerState::Failed
                }
                PeerState::Unresponsive => {
                    e.state = PeerState::Failed;
                    proof { lemma_same_waiting(before, distance, *e); }
                }
                PeerState::NotContacted | PeerState::Failed | PeerState::Succeeded => {
                    proof { assert(self.closest_peers@ == before); }
                    return false
                }
            },
        }

        true
    }

    /// Returns the list of peers for which the iterator is currently waiting
    /// for results.
    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub fn waiting(&self) -> impl Iterator<Item = &PeerId> {
        self.closest_peers
            .values()
            .filter_map(|peer| match peer.state {
                PeerState::Waiting(..) => Some(peer.key.preimage()),
                _ => None,
            })
    }

    /// Returns the number of peers for which the iterator is currently
    /// waiting for results.
    pub fn num_waiting(&self) -> usize {
        self.num_waiting
    }

    /// Returns true if the iterator is waiting for a response from the given peer.
    #[verifier::external] // [port, K2] reads `waiting`'s iterator
    pub fn is_waiting(&self, peer: &PeerId) -> bool {
        self.waiting().any(|p| peer == p)
    }

    /// Advances the state of the iterator, potentially getting a new peer to contact.
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] the key iterator is unmeasured here
    pub fn next(&mut self, now: Instant) -> (r: PeersIterState<'_>)
        requires old(self).wf(), crate::ports::kad::shims::web_time::clock_reading(now), // [port, K2] contract
        ensures self.wf(),
    {
        if let State::Finished = self.state {
            return PeersIterState::Finished;
        }

        // Count the number of peers that returned a result. If there is a
        // request in progress to one of the `num_results` closest peers, the
        // counter is set to `None` as the iterator can only finish once
        // `num_results` closest peers have responded (or there are no more
        // peers to contact, see `num_waiting`).
        let mut result_counter = Some(0);

        // Check if the iterator is at capacity w.r.t. the allowed parallelism.
        let at_capacity = self.at_capacity();

        // [port, K2, T3] `for peer in self.closest_peers.values_mut()` -> a loop over a snapshot of the
        // keys (in the same increasing order) that reaches each value through `get_mut` (vstd has no model
        // of mutable iteration; the raft-rs port's key-snapshot loops). The loop changes no key, so it
        // visits the same values in the same order. The one branch that returns a borrow of the value
        // records its key and leaves the loop, and the borrow is taken again below (a borrow returned
        // from inside a `get_mut` loop is rejected by the borrow checker).
        let mut keys: Vec<Distance> = Vec::new();
        let mut key_iter = self.closest_peers.keys();
        while let Some(k) = key_iter.next() {
            keys.push(*k);
        }
        let mut contacted: Option<Distance> = None;
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant_except_break
                contacted is None,
                self.num_waiting <= old(self).num_waiting,
            invariant
                ki <= keys@.len(),
                self.wf(),
                crate::ports::kad::shims::web_time::clock_reading(now),
                self.state != State::Finished,
                !at_capacity ==> old(self).num_waiting < usize::MAX,
                self.state == old(self).state, self.config == old(self).config,
                result_counter matches Some(c) ==> c < self.config.num_results.get(),
                contacted matches Some(k) ==> self.closest_peers@.contains_key(k),
            decreases keys@.len() - ki,
        {
            let ghost before = self.closest_peers@;
            let k = keys[ki];
            ki += 1;
            let peer = match crate::ports::kad::shims::std_specs::btree_get_mut(&mut self.closest_peers, &k) { // [port, K2, T9-call]
                Some(peer) => peer,
                None => {
                    proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                    continue
                }
            };
            match peer.state {
                PeerState::Waiting(timeout) => {
                    if now >= timeout {
                        // Unresponsive peers no longer count towards the limit for the
                        // bounded parallelism, though they might still be ongoing and
                        // their results can still be delivered to the iterator.
                        proof { lemma_unwaited(before, k, Peer { key: peer.key, state: PeerState::Unresponsive }); }
                        // [port, K2] `debug_assert!` -> `abort` (requires false)
                        if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                        self.num_waiting -= 1;
                        peer.state = PeerState::Unresponsive;
                        proof { assert(self.closest_peers@ == before.insert(k, Peer { key: before[k].key, state: PeerState::Unresponsive })); } // [port, K2]
                    } else if at_capacity {
                        // The iterator is still waiting for a result from a peer and is
                        // at capacity w.r.t. the maximum number of peers being waited on.
                        proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                        return PeersIterState::WaitingAtCapacity;
                    } else {
                        // The iterator is still waiting for a result from a peer and the
                        // `result_counter` did not yet reach `num_results`. Therefore
                        // the iterator is not yet done, regardless of already successful
                        // queries to peers farther from the target.
                        result_counter = None;
                        proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                    }
                }

                PeerState::Succeeded => {
                    proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                    if let Some(ref mut cnt) = result_counter {
                        *cnt += 1;
                        // If `num_results` successful results have been delivered for the
                        // closest peers, the iterator is done.
                        if *cnt >= self.config.num_results.get() {
                            self.state = State::Finished;
                            return PeersIterState::Finished;
                        }
                    }
                }

                PeerState::NotContacted => {
                    if !at_capacity {
                        let timeout = now + self.config.peer_timeout;
                        proof { lemma_waited(before, k, Peer { key: peer.key, state: PeerState::Waiting(timeout) }); }
                        peer.state = PeerState::Waiting(timeout);
                        proof { assert(self.closest_peers@ == before.insert(k, Peer { key: before[k].key, state: PeerState::Waiting(timeout) })); } // [port, K2]
                        self.num_waiting += 1;
                        // [port, K2, T3] `return PeersIterState::Waiting(Some(Cow::Borrowed(peer.key.preimage())))`
                        // -> leave with the key; the same return follows the loop
                        contacted = Some(k);
                        break;
                    } else {
                        proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                        return PeersIterState::WaitingAtCapacity;
                    }
                }

                PeerState::Unresponsive | PeerState::Failed => {
                    // Skip over unresponsive or failed peers.
                    proof { assert(self.closest_peers@ == before); } // [port, K2] nothing was written
                }
            }
        }
        if let Some(k) = contacted {
            match self.closest_peers.get(&k) {
                Some(peer) => return PeersIterState::Waiting(Some(Cow::Borrowed(peer.key.preimage()))),
                None => abort("the contacted peer is in the map"), // [port, K2] unreachable: the key was just written
            }
        }

        if self.num_waiting > 0 {
            // The iterator is still waiting for results and not at capacity w.r.t.
            // the allowed parallelism, but there are no new peers to contact
            // at the moment.
            PeersIterState::Waiting(None)
        } else {
            // The iterator is finished because all available peers have been contacted
            // and the iterator is not waiting for any more results.
            self.state = State::Finished;
            PeersIterState::Finished
        }
    }

    /// Immediately transitions the iterator to [`PeersIterState::Finished`].
    pub fn finish(&mut self) {
        self.state = State::Finished
    }

    /// Checks whether the iterator has finished.
    pub fn is_finished(&self) -> bool {
        self.state == State::Finished
    }

    /// Consumes the iterator, returning the closest peers.
    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub fn into_result(self) -> impl Iterator<Item = PeerId> {
        self.closest_peers
            .into_values()
            .filter_map(|peer| {
                if let PeerState::Succeeded = peer.state {
                    Some(peer.key.into_preimage())
                } else {
                    None
                }
            })
            .take(self.config.num_results.get())
    }

    /// Checks if the iterator is at capacity w.r.t. the permitted parallelism.
    ///
    /// While the iterator is stalled, up to `num_results` parallel requests
    /// are allowed. This is a slightly more permissive variant of the
    /// requirement that the initiator "resends the FIND_NODE to all of the
    /// k closest nodes it has not already queried".
    fn at_capacity(&self) -> (r: bool)
        ensures // [port, K2] contract
            !r ==> self.state != State::Finished,
            !r ==> self.num_waiting < usize::MAX,
    {
        match self.state {
            State::Stalled => {
                self.num_waiting
                    >= usize::max(self.config.num_results.get(), self.config.parallelism.get())
            }
            State::Iterating { .. } => self.num_waiting >= self.config.parallelism.get(),
            State::Finished => true,
        }
    }
}

////////////////////////////////////////////////////////////////////////////////
// Private state

/// Internal state of the iterator.
#[derive(Debug, PartialEq, Eq, Copy, Clone)]
enum State {
    /// The iterator is making progress by iterating towards `num_results` closest
    /// peers to the target with a maximum of `parallelism` peers for which the
    /// iterator is waiting for results at a time.
    ///
    /// > **Note**: When the iterator switches back to `Iterating` after being
    /// > `Stalled`, it may temporarily be waiting for more than `parallelism`
    /// > results from peers, with new peers only being considered once
    /// > the number pending results drops below `parallelism`.
    Iterating {
        /// The number of consecutive results that did not yield a peer closer
        /// to the target. When this number reaches `parallelism` and no new
        /// peer was discovered or at least `num_results` peers are known to
        /// the iterator, it is considered `Stalled`.
        no_progress: usize,
    },

    /// A iterator is stalled when it did not make progress after `parallelism`
    /// consecutive successful results (see `on_success`).
    ///
    /// While the iterator is stalled, the maximum allowed parallelism for pending
    /// results is increased to `num_results` in an attempt to finish the iterator.
    /// If the iterator can make progress again upon receiving the remaining
    /// results, it switches back to `Iterating`. Otherwise it will be finished.
    Stalled,

    /// The iterator is finished.
    ///
    /// A iterator finishes either when it has collected `num_results` results
    /// from the closest peers (not counting those that failed or are unresponsive)
    /// or because the iterator ran out of peers that have not yet delivered
    /// results (or failed).
    Finished,
}

/// Representation of a peer in the context of a iterator.
#[derive(Debug, Clone)]
struct Peer {
    key: Key<PeerId>,
    state: PeerState,
}

/// The state of a single `Peer`.
#[derive(Debug, Copy, Clone)]
enum PeerState {
    /// The peer has not yet been contacted.
    ///
    /// This is the starting state for every peer.
    NotContacted,

    /// The iterator is waiting for a result from the peer.
    Waiting(Instant),

    /// A result was not delivered for the peer within the configured timeout.
    ///
    /// The peer is not taken into account for the termination conditions
    /// of the iterator until and unless it responds.
    Unresponsive,

    /// Obtaining a result from the peer has failed.
    ///
    /// This is a final state, reached as a result of a call to `on_failure`.
    Failed,

    /// A successful result from the peer has been delivered.
    ///
    /// This is a final state, reached as a result of a call to `on_success`.
    Succeeded,
}

} // verus! [port, K2]

impl ClosestPeersIter { // [port, K2, T13-shell]
    /// Creates a new iterator with a default configuration.
    pub fn new<I>(target: KeyBytes, known_closest_peers: I) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
    {
        Self::with_config(
            ClosestPeersIterConfig::default(),
            target,
            known_closest_peers,
        )
    }

    /// Creates a new iterator with the given configuration.
    pub fn with_config<I, T>(
        config: ClosestPeersIterConfig,
        target: T,
        known_closest_peers: I,
    ) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
        T: Into<KeyBytes>,
    {
        let target = target.into();

        // Initialise the closest peers to start the iterator with.
        // [port, K2, T13-shell] the keys are taken here (the map to `(distance, Peer)` is pure, so it commutes
        // with `take`) and the map is built by `with_config_collected`
        let known = known_closest_peers.into_iter().take(K_VALUE.into()).collect::<Vec<_>>();

        Self::with_config_collected(config, target, known)
    }

    /// Callback for delivering the result of a successful request to a peer.
    pub fn on_success<I>(&mut self, peer: &PeerId, closer_peers: I) -> bool
    where
        I: IntoIterator<Item = PeerId>,
    {
        let closer_peers = closer_peers.into_iter().collect::<Vec<_>>();
        self.on_success_collected(peer, closer_peers)
    }
}

impl Default for ClosestPeersIterConfig {
    fn default() -> Self {
        ClosestPeersIterConfig {
            parallelism: ALPHA_VALUE,
            num_results: K_VALUE,
            peer_timeout: Duration::from_secs(10),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::iter;

    use crate::ports::kad::shims::libp2p_core::multihash::Multihash;
    use quickcheck::*;
    use crate::ports::kad::shims::rand::{RngExt, SeedableRng, rngs::StdRng};

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    fn random_peers<R: RngExt>(n: usize, g: &mut R) -> Vec<PeerId> {
        (0..n)
            .map(|_| {
                PeerId::from_multihash(
                    Multihash::wrap(SHA_256_MH, &g.random::<[u8; 32]>()).unwrap(),
                )
                .unwrap()
            })
            .collect()
    }

    fn sorted<T: AsRef<KeyBytes>>(target: &T, peers: &[Key<PeerId>]) -> bool {
        peers
            .windows(2)
            .all(|w| w[0].distance(&target) < w[1].distance(&target))
    }

    #[derive(Clone, Debug)]
    struct ArbitraryPeerId(PeerId);

    impl Arbitrary for ArbitraryPeerId {
        fn arbitrary(g: &mut Gen) -> ArbitraryPeerId {
            let hash: [u8; 32] = core::array::from_fn(|_| u8::arbitrary(g));
            let peer_id =
                PeerId::from_multihash(Multihash::wrap(SHA_256_MH, &hash).unwrap()).unwrap();
            ArbitraryPeerId(peer_id)
        }
    }

    impl Arbitrary for ClosestPeersIter {
        fn arbitrary(g: &mut Gen) -> ClosestPeersIter {
            let known_closest_peers = (0..g.gen_range(1..60u8))
                .map(|_| Key::from(ArbitraryPeerId::arbitrary(g).0))
                .collect::<Vec<_>>();
            let target = Key::from(ArbitraryPeerId::arbitrary(g).0);
            let config = ClosestPeersIterConfig {
                parallelism: NonZeroUsize::new(g.gen_range(1..10)).unwrap(),
                num_results: NonZeroUsize::new(g.gen_range(1..25)).unwrap(),
                peer_timeout: Duration::from_secs(g.gen_range(10..30)),
            };
            ClosestPeersIter::with_config(config, target, known_closest_peers)
        }
    }

    #[derive(Clone, Debug)]
    struct Seed([u8; 32]);

    impl Arbitrary for Seed {
        fn arbitrary(g: &mut Gen) -> Seed {
            let seed = core::array::from_fn(|_| u8::arbitrary(g));
            Seed(seed)
        }
    }

    #[test]
    fn new_iter() {
        fn prop(iter: ClosestPeersIter) {
            let target = iter.target;

            let (keys, states): (Vec<_>, Vec<_>) = iter
                .closest_peers
                .values()
                .map(|e| (e.key, &e.state))
                .unzip();

            let none_contacted = states.iter().all(|s| matches!(s, PeerState::NotContacted));

            assert!(none_contacted, "Unexpected peer state in new iterator.");
            assert!(
                sorted(&target, &keys),
                "Closest peers in new iterator not sorted by distance to target."
            );
            assert_eq!(
                iter.num_waiting(),
                0,
                "Unexpected peers in progress in new iterator."
            );
            assert_eq!(
                iter.into_result().count(),
                0,
                "Unexpected closest peers in new iterator"
            );
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_) -> _)
    }

    #[test]
    fn termination_and_parallelism() {
        fn prop(mut iter: ClosestPeersIter, seed: Seed) {
            let now = Instant::now();
            let mut rng = StdRng::from_seed(seed.0);

            let mut expected = iter
                .closest_peers
                .values()
                .map(|e| e.key)
                .collect::<Vec<_>>();
            let num_known = expected.len();
            let max_parallelism = usize::min(iter.config.parallelism.get(), num_known);

            let target = iter.target;
            let mut remaining;
            let mut num_failures = 0;

            'finished: loop {
                if expected.is_empty() {
                    break;
                }
                // Split off the next up to `parallelism` expected peers.
                else if expected.len() < max_parallelism {
                    remaining = Vec::new();
                } else {
                    remaining = expected.split_off(max_parallelism);
                }

                // Advance for maximum parallelism.
                for k in expected.iter() {
                    match iter.next(now) {
                        PeersIterState::Finished => break 'finished,
                        PeersIterState::Waiting(Some(p)) => assert_eq!(&*p, k.preimage()),
                        PeersIterState::Waiting(None) => panic!("Expected another peer."),
                        PeersIterState::WaitingAtCapacity => {
                            panic!("Unexpectedly reached capacity.")
                        }
                    }
                }
                let num_waiting = iter.num_waiting();
                assert_eq!(num_waiting, expected.len());

                // Check the bounded parallelism.
                if iter.at_capacity() {
                    assert_eq!(iter.next(now), PeersIterState::WaitingAtCapacity)
                }

                // Report results back to the iterator with a random number of "closer"
                // peers or an error, thus finishing the "in-flight requests".
                for (i, k) in expected.iter().enumerate() {
                    if rng.random_bool(0.75) {
                        let num_closer = rng.random_range(0..iter.config.num_results.get() + 1);
                        let closer_peers = random_peers(num_closer, &mut rng);
                        remaining.extend(closer_peers.iter().cloned().map(Key::from));
                        iter.on_success(k.preimage(), closer_peers);
                    } else {
                        num_failures += 1;
                        iter.on_failure(k.preimage());
                    }
                    assert_eq!(iter.num_waiting(), num_waiting - (i + 1));
                }

                // Re-sort the remaining expected peers for the next "round".
                remaining.sort_by_key(|k| target.distance(&k));

                expected = remaining
            }

            // The iterator must be finished.
            assert_eq!(iter.next(now), PeersIterState::Finished);
            assert_eq!(iter.state, State::Finished);

            // Determine if all peers have been contacted by the iterator. This _must_ be
            // the case if the iterator finished with fewer than the requested number
            // of results.
            let all_contacted = iter
                .closest_peers
                .values()
                .all(|e| !matches!(e.state, PeerState::NotContacted | PeerState::Waiting { .. }));

            let target = iter.target;
            let num_results = iter.config.num_results;
            let result = iter.into_result();
            let closest = result.map(Key::from).collect::<Vec<_>>();

            assert!(sorted(&target, &closest));

            if closest.len() < num_results.get() {
                // The iterator returned fewer results than requested. Therefore
                // either the initial number of known peers must have been
                // less than the desired number of results, or there must
                // have been failures.
                assert!(num_known < num_results.get() || num_failures > 0);
                // All peers must have been contacted.
                assert!(all_contacted, "Not all peers have been contacted.");
            } else {
                assert_eq!(num_results.get(), closest.len(), "Too  many results.");
            }
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _) -> _)
    }

    #[test]
    fn no_duplicates() {
        fn prop(mut iter: ClosestPeersIter, closer: ArbitraryPeerId) -> bool {
            let now = Instant::now();

            let closer = vec![closer.0];

            // A first peer reports a "closer" peer.
            let peer1 = match iter.next(now) {
                PeersIterState::Waiting(Some(p)) => p.into_owned(),
                _ => panic!("No peer."),
            };
            iter.on_success(&peer1, closer.clone());
            // Duplicate result from the same peer.
            iter.on_success(&peer1, closer.clone());

            // If there is a second peer, let it also report the same "closer" peer.
            match iter.next(now) {
                PeersIterState::Waiting(Some(p)) => {
                    let peer2 = p.into_owned();
                    assert!(iter.on_success(&peer2, closer.clone()))
                }
                PeersIterState::Finished => {}
                _ => panic!("Unexpectedly iter state."),
            };

            // The "closer" peer must only be in the iterator once.
            let n = iter
                .closest_peers
                .values()
                .filter(|e| e.key.preimage() == &closer[0])
                .count();
            assert_eq!(n, 1);

            true
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _) -> _)
    }

    #[test]
    fn timeout() {
        fn prop(mut iter: ClosestPeersIter) -> bool {
            let mut now = Instant::now();
            let peer = iter
                .closest_peers
                .values()
                .next()
                .unwrap()
                .key
                .into_preimage();

            // Poll the iterator for the first peer to be in progress.
            match iter.next(now) {
                PeersIterState::Waiting(Some(id)) => assert_eq!(&*id, &peer),
                _ => panic!(),
            }

            // Artificially advance the clock.
            now += iter.config.peer_timeout;

            // Advancing the iterator again should mark the first peer as unresponsive.
            let _ = iter.next(now);
            match &iter.closest_peers.values().next().unwrap() {
                Peer {
                    key,
                    state: PeerState::Unresponsive,
                } => {
                    assert_eq!(key.preimage(), &peer);
                }
                Peer { state, .. } => panic!("Unexpected peer state: {state:?}"),
            }

            let finished = iter.is_finished();
            iter.on_success(&peer, iter::empty());
            let closest = iter.into_result().collect::<Vec<_>>();

            if finished {
                // Delivering results when the iterator already finished must have
                // no effect.
                assert_eq!(Vec::<PeerId>::new(), closest)
            } else {
                // Unresponsive peers can still deliver results while the iterator
                // is not finished.
                assert_eq!(vec![peer], closest)
            }
            true
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_) -> _)
    }

    #[test]
    fn without_success_try_up_to_k_peers() {
        fn prop(mut iter: ClosestPeersIter) {
            let now = Instant::now();

            for _ in 0..(usize::min(iter.closest_peers.len(), K_VALUE.get())) {
                match iter.next(now) {
                    PeersIterState::Waiting(Some(p)) => {
                        let peer = p.clone().into_owned();
                        iter.on_failure(&peer);
                    }
                    _ => panic!("Expected iterator to yield another peer to query."),
                }
            }

            assert_eq!(PeersIterState::Finished, iter.next(now));
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_))
    }

    #[test]
    fn stalled_at_capacity() {
        fn prop(mut iter: ClosestPeersIter) {
            iter.state = State::Stalled;

            for i in 0..usize::max(iter.config.parallelism.get(), iter.config.num_results.get()) {
                iter.num_waiting = i;
                assert!(
                    !iter.at_capacity(),
                    "Iterator should not be at capacity if less than \
                     `max(parallelism, num_results)` requests are waiting.",
                )
            }

            iter.num_waiting =
                usize::max(iter.config.parallelism.get(), iter.config.num_results.get());
            assert!(
                iter.at_capacity(),
                "Iterator should be at capacity if `max(parallelism, num_results)` requests are \
                 waiting.",
            )
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_))
    }
}
