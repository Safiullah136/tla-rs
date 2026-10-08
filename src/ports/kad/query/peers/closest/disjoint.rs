//! Port of rust-libp2p `protocols/kad/src/query/peers/closest/disjoint.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2020 Parity Technologies (UK) Ltd.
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
    collections::HashMap,
    iter::{Cycle, Map, Peekable},
    ops::{Index, IndexMut, Range},
};

use super::*;

verus! { // [port, K7-2] the disjoint iterator, verified (coupling.md §16)
/// Wraps around a set of [`ClosestPeersIter`], enforcing a disjoint discovery
/// path per configured parallelism according to the S/Kademlia paper.
pub(crate) struct ClosestDisjointPeersIter {
    target: KeyBytes,

    /// The set of wrapped [`ClosestPeersIter`].
    iters: Vec<ClosestPeersIter>,
    /// Order in which to query the iterators ensuring fairness across
    /// [`ClosestPeersIter::next`] calls.
    // [port, K7-2, T3] `Cycle<Map<Range<usize>, fn(usize) -> IteratorIndex>>` -> the same value in the wrapper
    // `IterOrderK3` (the verifier does not model the adapters)
    iter_order: IterOrderK3,

    /// Mapping of contacted peers by their [`PeerId`] to [`PeerState`]
    /// containing the corresponding iterator indices as well as the response
    /// state.
    ///
    /// Used to track which iterator contacted which peer. See [`PeerState`]
    /// for details.
    contacted_peers: HashMap<PeerId, PeerState>,
}

/// [port, K7-2, T3] `iter_order`'s value: `(0..n).map(IteratorIndex as fn(usize) -> IteratorIndex).cycle()`. Trusted for
/// what it states: a position cycling through `0..n`, from 0.
#[verifier::external_body]
pub(crate) struct IterOrderK3(Cycle<Map<Range<usize>, fn(usize) -> IteratorIndex>>);

impl IterOrderK3 {
    pub(crate) uninterp spec fn n(&self) -> nat;
    pub(crate) uninterp spec fn pos(&self) -> nat;

    #[verifier::external_body]
    fn new(n: usize) -> (r: Self)
        ensures r.n() == n, r.pos() == 0,
    {
        IterOrderK3((0..n).map(IteratorIndex as fn(usize) -> IteratorIndex).cycle())
    }

    /// `iter_order.next().expect("Cycle never ends.")` (a cycle over a non-empty range never ends).
    #[verifier::external_body]
    fn next_k3(&mut self) -> (r: IteratorIndex)
        requires old(self).n() > 0,
        ensures r.0 == old(self).pos(), self.n() == old(self).n(), self.pos() == (old(self).pos() + 1) % old(self).n(),
    {
        self.0.next().expect("Cycle never ends.")
    }
}

broadcast use { // [port, K7-2] the contacted peers' map: its key model and its hasher
    crate::ports::kad::shims::libp2p_identity::axiom_peer_id_key_model,
    vstd::std_specs::hash::axiom_random_state_builds_valid_hashers,
    crate::ports::raftrs::shims::axiom_key_of,
};

/// [port, K7-2, T9-call] `peers.clone()` for a vector of keys (`Copy`): the same keys.
#[verifier::external_body]
fn keys_clone_k3(peers: &Vec<Key<PeerId>>) -> (r: Vec<Key<PeerId>>)
    ensures r@ == peers@,
{
    peers.clone()
}

/// [port, K7-2] A path's candidates after the outcome `o` of a request to `x` reached it: changed if the path has not
/// finished and waits for `x` (the spec's `path_outcome`).
pub(crate) open spec fn cands_outcome(c: vstd::map::Map<spec::PeerId, spec::Cand>, fin: bool, x: spec::PeerId, o: spec::Cand)
    -> vstd::map::Map<spec::PeerId, spec::Cand>
{
    if !fin && c.contains_key(x) && (c[x] == spec::Cand::Waiting || c[x] == spec::Cand::Unresponsive) { c.insert(x, o) } else { c }
}

/// [port, K7-2] A response state as the spec's candidate state (the spec's union view of a contacted peer).
pub(crate) open spec fn resp_cand(r: ResponseState) -> spec::Cand {
    match r { ResponseState::Waiting => spec::Cand::Waiting, ResponseState::Succeeded => spec::Cand::Succeeded,
        ResponseState::Failed => spec::Cand::Failed }
}

impl ClosestDisjointPeersIter {
    /// [port, K7-2] The iterator's invariant: its paths', one cycle position per path, owners among the paths.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.iters@.len() >= 1 && self.iter_order.n() == self.iters@.len() && self.iter_order.pos() < self.iters@.len()
        &&& forall|i: int| 0 <= i < self.iters@.len() ==> (#[trigger] self.iters@[i]).wf()
        &&& forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p)
                ==> (self.contacted_peers@[p].initiated_by.0 as int) < self.iters@.len()
    }
    /// [port, K7-2] The number of paths, each path, and the contacted peers: owner and outcome.
    pub(crate) closed spec fn npaths(&self) -> nat { self.iters@.len() }
    pub(crate) closed spec fn path(&self, i: int) -> ClosestPeersIter { self.iters@[i] }
    pub(crate) closed spec fn is_contacted(&self, p: PeerId) -> bool { self.contacted_peers@.contains_key(p) }
    pub(crate) closed spec fn owner_of(&self, p: PeerId) -> nat { self.contacted_peers@[p].initiated_by.0 as nat }
    pub(crate) closed spec fn cache_of(&self, p: PeerId) -> spec::Cand { resp_cand(self.contacted_peers@[p].response) }
    pub(crate) closed spec fn spec_target(&self) -> KeyBytes { self.target }

    /// [port, K7-2] Every path finished.
    pub(crate) open spec fn spec_finished(&self) -> bool {
        forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path(i).spec_finished()
    }

    /// [port, K7-2, T13-shell] `with_config` after its generic conversions: the known peers collected (`take(K_VALUE)`),
    /// one closest iterator per unit of parallelism over them; `(0..p).map(|_| ..).collect()` -> the same loop.
    pub(crate) fn with_config_collected(config: ClosestPeersIterConfig, target: KeyBytes, peers: Vec<Key<PeerId>>) -> (r: Self)
        requires
            bounded_dur(config.peer_timeout),
            forall|j: int| 0 <= j < peers@.len() ==> (#[trigger] peers@[j]).spec_bytes()
                == kb_of(peer_bytes(peers@[j].spec_preimage())),
        ensures
            r.wf(), r.npaths() == config.parallelism.get(), r.spec_target() == target,
            forall|p: PeerId| !r.is_contacted(p),
            forall|i: int| 0 <= i < r.npaths() ==> !(#[trigger] r.path(i)).spec_finished() && r.path(i).spec_target() == target
                && r.path(i).spec_num_results() == config.num_results.get()
                && (forall|x: spec::PeerId| #[trigger] r.path(i).cands().contains_key(x)
                    <==> exists|j: int| 0 <= j < peers@.len() && peer_rank((#[trigger] peers@[j]).spec_preimage()) == x)
                && (forall|x: spec::PeerId| #[trigger] r.path(i).cands().contains_key(x) ==> r.path(i).cands()[x] == spec::Cand::NotContacted),
    {
        let mut iters: Vec<ClosestPeersIter> = Vec::new();
        let n = config.parallelism.get();
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n, n == config.parallelism.get(), iters@.len() == k,
                bounded_dur(config.peer_timeout),
                forall|j: int| 0 <= j < peers@.len() ==> (#[trigger] peers@[j]).spec_bytes()
                    == kb_of(peer_bytes(peers@[j].spec_preimage())),
                forall|i: int| 0 <= i < k ==> (#[trigger] iters@[i]).wf() && !iters@[i].spec_finished()
                    && iters@[i].spec_target() == target && iters@[i].spec_num_results() == config.num_results.get()
                    && (forall|x: spec::PeerId| #[trigger] iters@[i].cands().contains_key(x)
                        <==> exists|j: int| 0 <= j < peers@.len() && peer_rank((#[trigger] peers@[j]).spec_preimage()) == x)
                    && (forall|x: spec::PeerId| #[trigger] iters@[i].cands().contains_key(x) ==> iters@[i].cands()[x] == spec::Cand::NotContacted),
            decreases n - k,
        {
            // [port, K7-2, T9-derive] `config.clone()` -> the derived clone written out; [T9-call] `peers.clone()` -> the forward
            // `keys_clone_k3`; `ClosestPeersIter::with_config` (a generic shell) -> its body, `with_config_collected`
            let cfg = ClosestPeersIterConfig { parallelism: config.parallelism, num_results: config.num_results,
                peer_timeout: config.peer_timeout };
            iters.push(ClosestPeersIter::with_config_collected(cfg, target, keys_clone_k3(&peers)));
            k += 1;
        }
        proof { vstd::std_specs::nonzero::axiom_nonzero_is_not_zero(config.parallelism); }
        let iters_len = iters.len();

        ClosestDisjointPeersIter {
            target,
            iters,
            iter_order: IterOrderK3::new(iters_len),
            contacted_peers: HashMap::new(),
        }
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
    pub(crate) fn on_failure(&mut self, peer: &PeerId) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            // [port, K7-2] contract: every path waiting for a contacted peer fails it; the outcome is recorded if its
            // owner took it
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && (p != *peer ==> self.cache_of(p) == old(self).cache_of(p)),
            old(self).is_contacted(*peer) ==> self.cache_of(*peer) == (if r { spec::Cand::Failed } else { old(self).cache_of(*peer) }),
            r ==> old(self).is_contacted(*peer),
            old(self).is_contacted(*peer) ==> r == {
                let o = old(self).path(old(self).owner_of(*peer) as int);
                !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                    && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_finished() == old(self).path(i).spec_finished()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && self.path(i).cands() == (if old(self).is_contacted(*peer) { cands_outcome(old(self).path(i).cands(),
                    old(self).path(i).spec_finished(), peer_rank(*peer), spec::Cand::Failed) } else { old(self).path(i).cands() }),
    {
        let mut updated = false;

        // [port, K7-2, T3] `if let Some(PeerState { initiated_by, response }) = self.contacted_peers.get_mut(peer)` ->
        // the owner read first (`get`), the response written through `get_mut` after the owner's callback (the same
        // order of effects: the owner, then the cache, then the other paths)
        let ghost old_self = *self;
        let owner: Option<usize> = match self.contacted_peers.get(peer) { Some(ps) => Some(ps.initiated_by.0), None => None };
        if let Some(initiated_by) = owner {
            updated = self.iters[initiated_by].on_failure(peer); // [port, K7-2, T3] `self.iters[*initiated_by]`: the `IndexMut` impl

            if updated {
                match self.contacted_peers.get_mut(peer) {
                    Some(ps) => { ps.response = ResponseState::Failed; }
                    None => {}
                }
            }

            // [port, K7-2, T3] `for (i, iter) in &mut self.iters.iter_mut().enumerate()` -> a loop over the indices
            let mut i: usize = 0;
            while i < self.iters.len()
                invariant
                    self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(), (initiated_by as int) < self.iters@.len(),
                    self.iter_order == old_self.iter_order, self.target == old_self.target,
                    self.contacted_peers@.dom() == old_self.contacted_peers@.dom(),
                    forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) ==> self.contacted_peers@[p].initiated_by
                        == old_self.contacted_peers@[p].initiated_by && (p != *peer ==> self.contacted_peers@[p] == old_self.contacted_peers@[p]),
                    self.contacted_peers@[*peer].response == (if updated { ResponseState::Failed } else { old_self.contacted_peers@[*peer].response }),
                    old_self.contacted_peers@.contains_key(*peer), old_self.contacted_peers@[*peer].initiated_by.0 == initiated_by,
                    updated == { let o = old_self.iters@[initiated_by as int];
                        !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                            && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive) },
                    forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                        && self.iters@[j].spec_finished() == old_self.iters@[j].spec_finished()
                        && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                        && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                        && self.iters@[j].cands() == (if j < i || j == initiated_by as int { cands_outcome(old_self.iters@[j].cands(),
                            old_self.iters@[j].spec_finished(), peer_rank(*peer), spec::Cand::Failed) } else { old_self.iters@[j].cands() }),
                decreases self.iters@.len() - i,
            {
                if i != initiated_by { // [port, K7-2, T3] `IteratorIndex(i) != *initiated_by`
                    // This iterator never triggered an actual request to the
                    // given peer - thus ignore the returned boolean.
                    self.iters[i].on_failure(peer);
                }
                i += 1;
            }
        }

        updated
    }

    /// Callback for delivering the result of a successful request to a peer.
    ///
    /// Delivering results of requests back to the iterator allows the iterator
    /// to make progress. The iterator is said to make progress either when the
    /// given `closer_peers` contain a peer closer to the target than any peer
    /// seen so far, or when the iterator did not yet accumulate `num_results`
    /// closest peers and `closer_peers` contains a new peer, regardless of its
    /// distance to the target.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub(crate) fn on_success_collected(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            // [port, K7-2] contract: the owner learns the reply, every other path waiting for the peer learns it answered;
            // the outcome is recorded if the owner took it
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && (p != *peer ==> self.cache_of(p) == old(self).cache_of(p)),
            old(self).is_contacted(*peer) ==> self.cache_of(*peer) == (if r { spec::Cand::Succeeded } else { old(self).cache_of(*peer) }),
            r ==> old(self).is_contacted(*peer),
            old(self).is_contacted(*peer) ==> r == {
                let o = old(self).path(old(self).owner_of(*peer) as int);
                !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                    && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_finished() == old(self).path(i).spec_finished()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && self.path(i).cands() == (if !old(self).is_contacted(*peer) { old(self).path(i).cands() }
                    else if i == old(self).owner_of(*peer) as int { if r { learn_cands(old(self).path(i).cands(), peer_rank(*peer),
                        closer_peers@.map_values(|p: PeerId| peer_rank(p))) } else { old(self).path(i).cands() } }
                    else { cands_outcome(old(self).path(i).cands(), old(self).path(i).spec_finished(), peer_rank(*peer),
                        spec::Cand::Succeeded) }),
    {
        let mut updated = false;

        // [port, K7-2, T3] as `on_failure`: the owner read first, the response written after the owner's callback
        let ghost old_self = *self;
        let owner: Option<usize> = match self.contacted_peers.get(peer) { Some(ps) => Some(ps.initiated_by.0), None => None };
        if let Some(initiated_by) = owner {
            // Pass the new `closer_peers` to the iterator that first yielded
            // the peer.
            updated = self.iters[initiated_by].on_success_collected(peer, closer_peers); // [port, K7-2, T3, T13-shell]

            if updated {
                // Mark the response as succeeded for future iterators yielding
                // this peer. There is no need to keep the `closer_peers`
                // around, given that they are only passed to the first
                // iterator.
                match self.contacted_peers.get_mut(peer) {
                    Some(ps) => { ps.response = ResponseState::Succeeded; }
                    None => {}
                }
            }

            // [port, K7-2, T3] `for (i, iter) in &mut self.iters.iter_mut().enumerate()` -> a loop over the indices
            let mut i: usize = 0;
            while i < self.iters.len()
                invariant
                    self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(), (initiated_by as int) < self.iters@.len(),
                    self.iter_order == old_self.iter_order, self.target == old_self.target,
                    self.contacted_peers@.dom() == old_self.contacted_peers@.dom(),
                    forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) ==> self.contacted_peers@[p].initiated_by
                        == old_self.contacted_peers@[p].initiated_by && (p != *peer ==> self.contacted_peers@[p] == old_self.contacted_peers@[p]),
                    self.contacted_peers@[*peer].response == (if updated { ResponseState::Succeeded } else { old_self.contacted_peers@[*peer].response }),
                    old_self.contacted_peers@.contains_key(*peer), old_self.contacted_peers@[*peer].initiated_by.0 == initiated_by,
                    updated == { let o = old_self.iters@[initiated_by as int];
                        !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                            && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive) },
                    forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                        && self.iters@[j].spec_finished() == old_self.iters@[j].spec_finished()
                        && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                        && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                        && self.iters@[j].cands() == (if j == initiated_by as int { if updated { learn_cands(old_self.iters@[j].cands(),
                                peer_rank(*peer), closer_peers@.map_values(|p: PeerId| peer_rank(p))) } else { old_self.iters@[j].cands() } }
                            else if j < i { cands_outcome(old_self.iters@[j].cands(), old_self.iters@[j].spec_finished(),
                                peer_rank(*peer), spec::Cand::Succeeded) } else { old_self.iters@[j].cands() }),
                decreases self.iters@.len() - i,
            {
                if i != initiated_by { // [port, K7-2, T3] `IteratorIndex(i) != *initiated_by`
                    // Only report the success to all remaining not-first
                    // iterators. Do not pass the `closer_peers` in order to
                    // uphold the S/Kademlia disjoint paths guarantee.
                    //
                    // This iterator never triggered an actual request to the
                    // given peer - thus ignore the returned boolean.
                    let ghost before = self.iters@[i as int];
                    self.iters[i].on_success_collected(peer, Vec::new()); // [port, K7-2, T13-shell] `std::iter::empty()`
                    proof {
                        let e = Seq::<PeerId>::empty().map_values(|p: PeerId| peer_rank(p));
                        assert(e =~= Seq::<spec::PeerId>::empty());
                        if before.cands().contains_key(peer_rank(*peer)) {
                            assert(learn_cands(before.cands(), peer_rank(*peer), e) =~= before.cands().insert(peer_rank(*peer), spec::Cand::Succeeded));
                        }
                    }
                }
                i += 1;
            }
        }

        updated
    }

    /// Immediately transitions the iterator to [`PeersIterState::Finished`].
    pub(crate) fn finish(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(), self.spec_finished(),
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && self.cache_of(p) == old(self).cache_of(p),
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).cands() == old(self).path(i).cands()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results(),
    {
        // [port, K7-2, T3] `for iter in &mut self.iters` -> a loop over the indices
        let ghost old_self = *self;
        let mut i: usize = 0;
        while i < self.iters.len()
            invariant
                self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(),
                self.iter_order == old_self.iter_order, self.target == old_self.target,
                self.contacted_peers == old_self.contacted_peers,
                forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                    && self.iters@[j].cands() == old_self.iters@[j].cands()
                    && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                    && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                    && (j < i ==> self.iters@[j].spec_finished()),
            decreases self.iters@.len() - i,
        {
            self.iters[i].finish();
            i += 1;
        }
    }

    /// Checks whether the iterator has finished.
    pub(crate) fn is_finished(&self) -> (r: bool)
        requires self.wf(),
        ensures r == self.spec_finished(),
    {
        // [port, K7-2, T3] `self.iters.iter().all(|i| i.is_finished())` -> the same loop, stopping at the first unfinished
        let mut i: usize = 0;
        while i < self.iters.len()
            invariant i <= self.iters@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.iters@[j]).spec_finished(),
            decreases self.iters@.len() - i,
        {
            if !self.iters[i].is_finished() {
                proof { assert(!self.path(i as int).spec_finished()); }
                return false;
            }
            i += 1;
        }
        true
    }

    /// [port, K7-2, T13-shell] `finish_paths` over the collected peers: the path that contacted any of them finishes.
    pub(crate) fn finish_paths_collected(&mut self, peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            r == self.spec_finished(),
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && self.cache_of(p) == old(self).cache_of(p),
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).cands() == old(self).path(i).cands()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && (old(self).path(i).spec_finished() ==> self.path(i).spec_finished()),
    {
        let ghost old_self = *self;
        let mut k: usize = 0;
        while k < peers.len()
            invariant
                self.iters@.len() == old_self.iters@.len(), k <= peers@.len(),
                self.iter_order == old_self.iter_order, self.target == old_self.target,
                self.contacted_peers == old_self.contacted_peers,
                forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p)
                    ==> (self.contacted_peers@[p].initiated_by.0 as int) < self.iters@.len(),
                forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                    && self.iters@[j].cands() == old_self.iters@[j].cands()
                    && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                    && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                    && (old_self.iters@[j].spec_finished() ==> self.iters@[j].spec_finished()),
            decreases peers@.len() - k,
        {
            // [port, K7-2, T3] `if let Some(PeerState { initiated_by, .. }) = self.contacted_peers.get_mut(peer)` -> `get`
            // (only read)
            let owner: Option<usize> = match self.contacted_peers.get(&peers[k]) { Some(ps) => Some(ps.initiated_by.0), None => None };
            if let Some(initiated_by) = owner {
                self.iters[initiated_by].finish();
            }
            k += 1;
        }

        self.is_finished()
    }
}
} // verus! [port, K7-2]

impl ClosestDisjointPeersIter {
    /// Creates a new iterator with a default configuration.
    #[cfg(test)]
    pub(crate) fn new<I>(target: KeyBytes, known_closest_peers: I) -> Self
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
    pub(crate) fn with_config<I, T>(
        config: ClosestPeersIterConfig,
        target: T,
        known_closest_peers: I,
    ) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
        T: Into<KeyBytes> + Clone,
    {
        // [port, K7-2, T13-shell] the peers collected as upstream collects them; the rest is `with_config_collected`
        // (in `verus!`): one closest iterator per unit of parallelism over them. NOTE (upstream): All
        // [`ClosestPeersIter`] share the same set of peers at initialization. The
        // [`ClosestDisjointPeersIter.contacted_peers`] mapping ensures that a successful response from a peer is only
        // ever passed to a single [`ClosestPeersIter`]. See [`ClosestDisjointPeersIter::on_success`] for details.
        let peers = known_closest_peers
            .into_iter()
            .take(K_VALUE.get())
            .collect::<Vec<_>>();
        Self::with_config_collected(config, target.into(), peers)
    }

    /// Callback for delivering the result of a successful request to a peer (upstream's documentation is on
    /// `on_success_collected`).
    // [port, K7-2, T13-shell] the closer peers collected; the body is `on_success_collected`, in `verus!`
    pub(crate) fn on_success<I>(&mut self, peer: &PeerId, closer_peers: I) -> bool
    where
        I: IntoIterator<Item = PeerId>,
    {
        self.on_success_collected(peer, closer_peers.into_iter().collect())
    }

    pub(crate) fn next(&mut self, now: Instant) -> PeersIterState<'_> {
        let mut state = None;

        // Ensure querying each iterator at most once.
        for _ in 0..self.iters.len() {
            let i = self.iter_order.next_k3(); // [port, K7-2, T3] the wrapped cycle (`IterOrderK3`)
            let iter = &mut self.iters[i];

            loop {
                match iter.next(now) {
                    PeersIterState::Waiting(None) => {
                        match state {
                            Some(PeersIterState::Waiting(Some(_))) => {
                                // [`ClosestDisjointPeersIter::next`] returns immediately once a
                                // [`ClosestPeersIter`] yielded a peer. Thus this state is
                                // unreachable.
                                unreachable!();
                            }
                            Some(PeersIterState::Waiting(None)) => {}
                            Some(PeersIterState::WaitingAtCapacity) => {
                                // At least one ClosestPeersIter is no longer at capacity, thus the
                                // composite ClosestDisjointPeersIter is no longer at capacity.
                                state = Some(PeersIterState::Waiting(None))
                            }
                            Some(PeersIterState::Finished) => {
                                // `state` is never set to `Finished`.
                                unreachable!();
                            }
                            None => state = Some(PeersIterState::Waiting(None)),
                        };

                        break;
                    }
                    PeersIterState::Waiting(Some(peer)) => {
                        match self.contacted_peers.get_mut(&*peer) {
                            Some(PeerState { response, .. }) => {
                                // Another iterator already contacted this peer.
                                let peer = peer.into_owned();

                                match response {
                                    // The iterator will be notified later whether the given node
                                    // was successfully contacted or not. See
                                    // [`ClosestDisjointPeersIter::on_success`] for details.
                                    ResponseState::Waiting => {}
                                    ResponseState::Succeeded => {
                                        // Given that iterator was not the first to contact the peer
                                        // it will not be made aware of the closer peers discovered
                                        // to uphold the S/Kademlia disjoint paths guarantee. See
                                        // [`ClosestDisjointPeersIter::on_success`] for details.
                                        iter.on_success(&peer, std::iter::empty());
                                    }
                                    ResponseState::Failed => {
                                        iter.on_failure(&peer);
                                    }
                                }
                            }
                            None => {
                                // The iterator is the first to contact this peer.
                                self.contacted_peers
                                    .insert(peer.clone().into_owned(), PeerState::new(i));
                                return PeersIterState::Waiting(Some(Cow::Owned(
                                    peer.into_owned(),
                                )));
                            }
                        }
                    }
                    PeersIterState::WaitingAtCapacity => {
                        match state {
                            Some(PeersIterState::Waiting(Some(_))) => {
                                // [`ClosestDisjointPeersIter::next`] returns immediately once a
                                // [`ClosestPeersIter`] yielded a peer. Thus this state is
                                // unreachable.
                                unreachable!();
                            }
                            Some(PeersIterState::Waiting(None)) => {}
                            Some(PeersIterState::WaitingAtCapacity) => {}
                            Some(PeersIterState::Finished) => {
                                // `state` is never set to `Finished`.
                                unreachable!();
                            }
                            None => state = Some(PeersIterState::WaitingAtCapacity),
                        };

                        break;
                    }
                    PeersIterState::Finished => break,
                }
            }
        }

        state.unwrap_or(PeersIterState::Finished)
    }

    /// Finishes all paths containing one of the given peers.
    ///
    /// See [`crate::ports::kad::query::Query::try_finish`] for details.
    // [port, K7-2, T13-shell] the peers collected; the body is `finish_paths_collected`, in `verus!`
    pub(crate) fn finish_paths<'a, I>(&mut self, peers: I) -> bool
    where
        I: IntoIterator<Item = &'a PeerId>,
    {
        self.finish_paths_collected(peers.into_iter().copied().collect())
    }

    /// Note: In the case of no adversarial peers or connectivity issues along
    ///       any path, all paths return the same result, deduplicated through
    ///       the `ResultIter`, thus overall `into_result` returns
    ///       `num_results`. In the case of adversarial peers or connectivity
    ///       issues `ClosestDisjointPeersIter` tries to return the
    ///       `num_results` closest benign peers, but as it can not
    ///       differentiate benign from faulty paths it as well returns faulty
    ///       peers and thus overall returns more than `num_results` peers.
    pub(crate) fn into_result(self) -> impl Iterator<Item = PeerId> {
        let result_per_path = self
            .iters
            .into_iter()
            .map(|iter| iter.into_result().map(Key::from));

        ResultIter::new(self.target, result_per_path).map(Key::into_preimage)
    }
}

verus! { // [port, K3] the methods a `Query` calls, as signature-level forwards: the disjoint iterator is outside the gate (K7)
impl ClosestDisjointPeersIter {
    #[verifier::external_body]
    pub(crate) fn next_k3(&mut self, now: Instant) -> PeersIterState<'_> { self.next(now) }
    #[verifier::external_body]
    pub(crate) fn with_config_k3(config: ClosestPeersIterConfig, target: KeyBytes, known: Vec<Key<PeerId>>) -> Self {
        Self::with_config(config, target, known)
    }
}
} // verus! [port, K3]

verus! { // [port, K7-2] the iterator's small types, visible to the verifier
/// Index into the [`ClosestDisjointPeersIter`] `iters` vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IteratorIndex(pub(crate) usize); // [port, K7-2, T9-vis] `pub(crate)`: the contracts name it
} // verus! [port, K7-2]

impl Index<IteratorIndex> for Vec<ClosestPeersIter> {
    type Output = ClosestPeersIter;

    fn index(&self, index: IteratorIndex) -> &Self::Output {
        &self[index.0]
    }
}

impl IndexMut<IteratorIndex> for Vec<ClosestPeersIter> {
    fn index_mut(&mut self, index: IteratorIndex) -> &mut Self::Output {
        &mut self[index.0]
    }
}

verus! { // [port, K7-2]
/// State tracking the iterator that yielded (i.e. tried to contact) a peer. See
/// [`ClosestDisjointPeersIter::on_success`] for details.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct PeerState { // [port, K7-2, T9-vis] `pub(crate)`, and its fields: the contracts name them
    /// First iterator to yield the peer. Will be notified both of the outcome
    /// (success/failure) as well as the closer peers.
    pub(crate) initiated_by: IteratorIndex,
    /// Keeping track of the response state. In case other iterators later on
    /// yield the same peer, they can be notified of the response outcome.
    pub(crate) response: ResponseState,
}

impl PeerState {
    fn new(initiated_by: IteratorIndex) -> (r: Self)
        ensures r.initiated_by == initiated_by, r.response == ResponseState::Waiting, // [port, K7-2] contract
    {
        PeerState {
            initiated_by,
            response: ResponseState::Waiting,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ResponseState { // [port, K7-2, T9-vis] `pub(crate)`
    Waiting,
    Succeeded,
    Failed,
}
} // verus! [port, K7-2]

/// Iterator combining the result of multiple [`ClosestPeersIter`] into a single
/// deduplicated ordered iterator.
// Note: This operates under the assumption that `I` is ordered.
#[derive(Clone, Debug)]
struct ResultIter<I>
where
    I: Iterator<Item = Key<PeerId>>,
{
    target: KeyBytes,
    iters: Vec<Peekable<I>>,
}

impl<I: Iterator<Item = Key<PeerId>>> ResultIter<I> {
    fn new(target: KeyBytes, iters: impl Iterator<Item = I>) -> Self {
        ResultIter {
            target,
            iters: iters.map(Iterator::peekable).collect(),
        }
    }
}

impl<I: Iterator<Item = Key<PeerId>>> Iterator for ResultIter<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        let target = &self.target;

        self.iters
            .iter_mut()
            // Find the iterator with the next closest peer.
            .fold(Option::<&mut Peekable<_>>::None, |iter_a, iter_b| {
                let Some(iter_a) = iter_a else {
                    return Some(iter_b);
                };

                match (iter_a.peek(), iter_b.peek()) {
                    (Some(next_a), Some(next_b)) => {
                        if next_a == next_b {
                            // Remove from one for deduplication.
                            iter_b.next();
                            return Some(iter_a);
                        }

                        if target.distance(next_a) < target.distance(next_b) {
                            Some(iter_a)
                        } else {
                            Some(iter_b)
                        }
                    }
                    (Some(_), None) => Some(iter_a),
                    (None, Some(_)) => Some(iter_b),
                    (None, None) => None,
                }
            })
            // Pop off the next closest peer from that iterator.
            .and_then(Iterator::next)
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::HashSet, iter};

    use crate::ports::kad::shims::libp2p_core::multihash::Multihash;
    use quickcheck::*;

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    impl Arbitrary for ResultIter<std::vec::IntoIter<Key<PeerId>>> {
        fn arbitrary(g: &mut Gen) -> Self {
            let target = Target::arbitrary(g).0;
            let num_closest_iters = g.gen_range(0..20 + 1);
            let peers = random_peers(g.gen_range(0..20 * num_closest_iters + 1), g);

            let iters = (0..num_closest_iters).map(|_| {
                let num_peers = g.gen_range(0..20 + 1);
                let mut peers = g
                    .choose_multiple(&peers, num_peers)
                    .cloned()
                    .map(Key::from)
                    .collect::<Vec<_>>();

                peers.sort_unstable_by_key(|a| target.distance(a));

                peers.into_iter()
            });

            ResultIter::new(target, iters)
        }

        fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
            let peers = self
                .iters
                .clone()
                .into_iter()
                .flatten()
                .collect::<HashSet<_>>()
                .into_iter()
                .collect::<Vec<_>>();

            let iters = self
                .iters
                .clone()
                .into_iter()
                .map(|iter| iter.collect::<Vec<_>>())
                .collect();

            Box::new(ResultIterShrinker {
                target: self.target,
                peers,
                iters,
            })
        }
    }

    struct ResultIterShrinker {
        target: KeyBytes,
        peers: Vec<Key<PeerId>>,
        iters: Vec<Vec<Key<PeerId>>>,
    }

    impl Iterator for ResultIterShrinker {
        type Item = ResultIter<std::vec::IntoIter<Key<PeerId>>>;

        /// Return an iterator of [`ResultIter`]s with each of them missing a
        /// different peer from the original set.
        fn next(&mut self) -> Option<Self::Item> {
            // The peer that should not be included.
            let peer = self.peers.pop()?;

            let iters = self.iters.clone().into_iter().filter_map(|mut iter| {
                iter.retain(|p| p != &peer);
                if iter.is_empty() {
                    return None;
                }
                Some(iter.into_iter())
            });

            Some(ResultIter::new(self.target, iters))
        }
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

    #[derive(Clone, Debug)]
    struct Target(KeyBytes);

    impl Arbitrary for Target {
        fn arbitrary(g: &mut Gen) -> Self {
            let peer_id = ArbitraryPeerId::arbitrary(g).0;
            Target(Key::from(peer_id).into())
        }
    }

    fn random_peers(n: usize, g: &mut Gen) -> Vec<PeerId> {
        (0..n).map(|_| ArbitraryPeerId::arbitrary(g).0).collect()
    }

    #[test]
    fn result_iter_returns_deduplicated_ordered_peer_id_stream() {
        fn prop(result_iter: ResultIter<std::vec::IntoIter<Key<PeerId>>>) {
            let expected = {
                let mut deduplicated = result_iter
                    .clone()
                    .iters
                    .into_iter()
                    .flatten()
                    .collect::<HashSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>();

                deduplicated.sort_unstable_by(|a, b| {
                    result_iter
                        .target
                        .distance(a)
                        .cmp(&result_iter.target.distance(b))
                });

                deduplicated
            };

            assert_eq!(expected, result_iter.collect::<Vec<_>>());
        }

        QuickCheck::new().quickcheck(prop as fn(_))
    }

    #[derive(Debug, Clone)]
    struct Parallelism(NonZeroUsize);

    impl Arbitrary for Parallelism {
        fn arbitrary(g: &mut Gen) -> Self {
            Parallelism(NonZeroUsize::new(g.gen_range(1..10)).unwrap())
        }
    }

    #[derive(Debug, Clone)]
    struct NumResults(NonZeroUsize);

    impl Arbitrary for NumResults {
        fn arbitrary(g: &mut Gen) -> Self {
            NumResults(NonZeroUsize::new(g.gen_range(1..K_VALUE.get())).unwrap())
        }
    }

    impl Arbitrary for ClosestPeersIterConfig {
        fn arbitrary(g: &mut Gen) -> Self {
            ClosestPeersIterConfig {
                parallelism: Parallelism::arbitrary(g).0,
                num_results: NumResults::arbitrary(g).0,
                peer_timeout: Duration::from_secs(1),
            }
        }
    }

    #[test]
    fn s_kademlia_disjoint_paths() {
        let now = Instant::now();
        let target: KeyBytes = Key::from(PeerId::random()).into();

        let mut pool = [0; 12]
            .iter()
            .map(|_| Key::from(PeerId::random()))
            .collect::<Vec<_>>();

        pool.sort_unstable_by_key(|a| target.distance(a));

        let known_closest_peers = pool.split_off(pool.len() - 3);

        let config = ClosestPeersIterConfig {
            parallelism: NonZeroUsize::new(3).unwrap(),
            num_results: NonZeroUsize::new(3).unwrap(),
            ..ClosestPeersIterConfig::default()
        };

        let mut peers_iter =
            ClosestDisjointPeersIter::with_config(config, target, known_closest_peers.clone());

        ////////////////////////////////////////////////////////////////////////
        // First round.

        for _ in 0..3 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                assert!(known_closest_peers.contains(&Key::from(peer)));
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        assert_eq!(PeersIterState::WaitingAtCapacity, peers_iter.next(now),);

        let response_2 = pool.split_off(pool.len() - 3);
        let response_3 = pool.split_off(pool.len() - 3);
        // Keys are closer than any of the previous two responses from honest
        // node 1 and 2.
        let malicious_response_1 = pool.split_off(pool.len() - 3);

        // Response from malicious peer 1.
        peers_iter.on_success(
            known_closest_peers[0].preimage(),
            malicious_response_1
                .clone()
                .into_iter()
                .map(|k| *k.preimage()),
        );

        // Response from peer 2.
        peers_iter.on_success(
            known_closest_peers[1].preimage(),
            response_2.clone().into_iter().map(|k| *k.preimage()),
        );

        // Response from peer 3.
        peers_iter.on_success(
            known_closest_peers[2].preimage(),
            response_3.clone().into_iter().map(|k| *k.preimage()),
        );

        ////////////////////////////////////////////////////////////////////////
        // Second round.

        let mut next_to_query = vec![];
        for _ in 0..3 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                next_to_query.push(peer)
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        // Expect a peer from each disjoint path.
        assert!(next_to_query.contains(malicious_response_1[0].preimage()));
        assert!(next_to_query.contains(response_2[0].preimage()));
        assert!(next_to_query.contains(response_3[0].preimage()));

        for peer in next_to_query {
            peers_iter.on_success(&peer, vec![]);
        }

        // Mark all remaining peers as succeeded.
        for _ in 0..6 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                peers_iter.on_success(&peer, vec![]);
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        assert_eq!(PeersIterState::Finished, peers_iter.next(now),);

        let final_peers: Vec<_> = peers_iter.into_result().collect();

        // Expect final result to contain peer from each disjoint path, even
        // though not all are among the best ones.
        assert!(final_peers.contains(malicious_response_1[0].preimage()));
        assert!(final_peers.contains(response_2[0].preimage()));
        assert!(final_peers.contains(response_3[0].preimage()));
    }

    #[derive(Clone)]
    struct Graph(HashMap<PeerId, Peer>);

    impl std::fmt::Debug for Graph {
        fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            fmt.debug_list().entries(self.0.keys()).finish()
        }
    }

    impl Arbitrary for Graph {
        fn arbitrary(g: &mut Gen) -> Self {
            let mut peer_ids = random_peers(g.gen_range(K_VALUE.get()..200), g)
                .into_iter()
                .map(|peer_id| (peer_id, Key::from(peer_id)))
                .collect::<Vec<_>>();

            // Make each peer aware of its direct neighborhood.
            let mut peers = peer_ids
                .clone()
                .into_iter()
                .map(|(peer_id, key)| {
                    peer_ids.sort_unstable_by_key(|(_, a)| key.distance(a));

                    assert_eq!(peer_id, peer_ids[0].0);

                    let known_peers = peer_ids
                        .iter()
                        // Skip itself.
                        .skip(1)
                        .take(K_VALUE.get())
                        .cloned()
                        .collect::<Vec<_>>();

                    (peer_id, Peer { known_peers })
                })
                .collect::<HashMap<_, _>>();

            // Make each peer aware of a random set of other peers within the graph.
            for (peer_id, peer) in peers.iter_mut() {
                g.shuffle(&mut peer_ids);

                let num_peers = g.gen_range(K_VALUE.get()..peer_ids.len() + 1);
                let mut random_peer_ids = g
                    .choose_multiple(&peer_ids, num_peers)
                    // Make sure not to include itself.
                    .filter(|(id, _)| peer_id != id)
                    .cloned()
                    .collect::<Vec<_>>();

                peer.known_peers.append(&mut random_peer_ids);
                peer.known_peers = std::mem::take(&mut peer.known_peers)
                    // Deduplicate peer ids.
                    .into_iter()
                    .collect::<HashSet<_>>()
                    .into_iter()
                    .collect();
            }

            Graph(peers)
        }
    }

    impl Graph {
        fn get_closest_peer(&self, target: &KeyBytes) -> PeerId {
            *self
                .0
                .keys()
                .map(|peer_id| (target.distance(&Key::from(*peer_id)), peer_id))
                .fold(None, |acc, (distance_b, peer_id_b)| match acc {
                    None => Some((distance_b, peer_id_b)),
                    Some((distance_a, peer_id_a)) => {
                        if distance_a < distance_b {
                            Some((distance_a, peer_id_a))
                        } else {
                            Some((distance_b, peer_id_b))
                        }
                    }
                })
                .expect("Graph to have at least one peer.")
                .1
        }
    }

    #[derive(Debug, Clone)]
    struct Peer {
        known_peers: Vec<(PeerId, Key<PeerId>)>,
    }

    impl Peer {
        fn get_closest_peers(&mut self, target: &KeyBytes) -> Vec<PeerId> {
            self.known_peers
                .sort_unstable_by_key(|(_, a)| target.distance(a));

            self.known_peers
                .iter()
                .take(K_VALUE.get())
                .map(|(id, _)| id)
                .cloned()
                .collect()
        }
    }

    enum PeerIterator {
        Disjoint(ClosestDisjointPeersIter),
        Closest(ClosestPeersIter),
    }

    impl PeerIterator {
        fn next(&mut self, now: Instant) -> PeersIterState<'_> {
            match self {
                PeerIterator::Disjoint(iter) => iter.next(now),
                PeerIterator::Closest(iter) => iter.next(now),
            }
        }

        fn on_success(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) {
            match self {
                PeerIterator::Disjoint(iter) => iter.on_success(peer, closer_peers),
                PeerIterator::Closest(iter) => iter.on_success(peer, closer_peers),
            };
        }

        fn into_result(self) -> Vec<PeerId> {
            match self {
                PeerIterator::Disjoint(iter) => iter.into_result().collect(),
                PeerIterator::Closest(iter) => iter.into_result().collect(),
            }
        }
    }

    /// Ensure [`ClosestPeersIter`] and [`ClosestDisjointPeersIter`] yield same closest peers.
    #[test]
    fn closest_and_disjoint_closest_yield_same_result() {
        fn prop(
            target: Target,
            graph: Graph,
            parallelism: Parallelism,
            num_results: NumResults,
        ) -> TestResult {
            if parallelism.0 > num_results.0 {
                return TestResult::discard();
            }

            let target: KeyBytes = target.0;
            let closest_peer = graph.get_closest_peer(&target);

            let mut known_closest_peers = graph
                .0
                .iter()
                .take(K_VALUE.get())
                .map(|(key, _peers)| Key::from(*key))
                .collect::<Vec<_>>();
            known_closest_peers.sort_unstable_by_key(|a| target.distance(a));

            let cfg = ClosestPeersIterConfig {
                parallelism: parallelism.0,
                num_results: num_results.0,
                ..ClosestPeersIterConfig::default()
            };

            let closest = drive_to_finish(
                PeerIterator::Closest(ClosestPeersIter::with_config(
                    cfg.clone(),
                    target,
                    known_closest_peers.clone(),
                )),
                graph.clone(),
                &target,
            );

            let disjoint = drive_to_finish(
                PeerIterator::Disjoint(ClosestDisjointPeersIter::with_config(
                    cfg,
                    target,
                    known_closest_peers.clone(),
                )),
                graph,
                &target,
            );

            assert!(
                closest.contains(&closest_peer),
                "Expected `ClosestPeersIter` to find closest peer.",
            );
            assert!(
                disjoint.contains(&closest_peer),
                "Expected `ClosestDisjointPeersIter` to find closest peer.",
            );

            assert!(
                closest.len() == num_results.0.get(),
                "Expected `ClosestPeersIter` to find `num_results` closest \
                 peers."
            );
            assert!(
                disjoint.len() >= num_results.0.get(),
                "Expected `ClosestDisjointPeersIter` to find at least \
                 `num_results` closest peers."
            );

            if closest.len() > disjoint.len() {
                let closest_only = closest.difference(&disjoint).collect::<Vec<_>>();

                panic!(
                    "Expected `ClosestDisjointPeersIter` to find all peers \
                     found by `ClosestPeersIter`, but it did not find {closest_only:?}.",
                );
            };

            TestResult::passed()
        }

        fn drive_to_finish(
            mut iter: PeerIterator,
            mut graph: Graph,
            target: &KeyBytes,
        ) -> HashSet<PeerId> {
            let now = Instant::now();
            loop {
                match iter.next(now) {
                    PeersIterState::Waiting(Some(peer_id)) => {
                        let peer_id = peer_id.clone().into_owned();
                        let closest_peers =
                            graph.0.get_mut(&peer_id).unwrap().get_closest_peers(target);
                        iter.on_success(&peer_id, closest_peers);
                    }
                    PeersIterState::WaitingAtCapacity | PeersIterState::Waiting(None) => {
                        panic!("There is never more than one request in flight.")
                    }
                    PeersIterState::Finished => break,
                }
            }

            let mut result = iter
                .into_result()
                .into_iter()
                .map(Key::from)
                .collect::<Vec<_>>();
            result.sort_unstable_by_key(|a| target.distance(a));
            result.into_iter().map(|k| k.into_preimage()).collect()
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _, _, _) -> _)
    }

    #[test]
    fn failure_can_not_overwrite_previous_success() {
        let now = Instant::now();
        let peer = PeerId::random();
        let mut iter = ClosestDisjointPeersIter::new(
            Key::from(PeerId::random()).into(),
            iter::once(Key::from(peer)),
        );

        assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(_))));

        // Expect peer to be marked as succeeded.
        assert!(iter.on_success(&peer, iter::empty()));
        assert_eq!(
            iter.contacted_peers.get(&peer),
            Some(&PeerState {
                initiated_by: IteratorIndex(0),
                response: ResponseState::Succeeded,
            })
        );

        // Expect peer to stay marked as succeeded.
        assert!(!iter.on_failure(&peer));
        assert_eq!(
            iter.contacted_peers.get(&peer),
            Some(&PeerState {
                initiated_by: IteratorIndex(0),
                response: ResponseState::Succeeded,
            })
        );
    }
}
