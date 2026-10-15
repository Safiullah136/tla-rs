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

//! Complete single-path lifecycle port of rust-libp2p 4c083786 closest.rs.
//! Transformations: distance-keyed BTreeMap -> sorted aligned key/status Vecs;
//! PeerId/SHA256/XOR -> precomputed Distance host input; Instant/Duration ->
//! checked u64 ticks; borrowed PeerId output -> current index plus stable key.
//! Branch order, frozen response range, OR progress and write order are retained.
//! `from_snapshot` is only the exhaustive scan adapter, not a production constructor.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
#[path = "ordered.rs"]
pub(crate) mod ordered_impl;
use self::ordered_impl::*;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub enum Poll { Contact(usize), Waiting, AtCapacity, Finished }

pub struct Lookup {
    pub peers: Vec<PeerState>,
    pub keys: Vec<Distance>,
    pub num_waiting: usize,
    pub finished: bool,
    pub k: usize,
    pub alpha: usize,
    pub stalled: bool,
    pub no_progress: usize,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}

impl Lookup {
    pub open spec fn state(self) -> State {
        State { keys: self.keys@, peers: self.peers@, num_waiting: self.num_waiting as nat,
            finished: self.finished, k: self.k as nat, alpha: self.alpha as nat,
            stalled: self.stalled, no_progress: self.no_progress as nat }
    }

    pub open spec fn inv(self) -> bool {
        &&& self.k > 0
        &&& self.alpha > 0
        &&& wf(self.state())
        &&& log_wf(self.initial@, self.log@)
        &&& self.state() == replay(self.initial@, self.log@)
    }

    pub open spec fn capacity(self) -> nat {
        if self.stalled && self.k > self.alpha { self.k as nat } else { self.alpha as nat }
    }

    /// Snapshot-only scan harness adapter. Synthetic keys preserve input ranks.
    pub fn from_snapshot(peers: Vec<PeerState>, k: usize, alpha: usize, stalled: bool, finished: bool) -> (s: Self)
        requires k > 0, alpha > 0,
        ensures
            s.inv(), s.peers@ == peers@, s.k == k, s.alpha == alpha,
            s.stalled == stalled, s.finished == finished, s.log@.len() == 0,
    {
        let mut num_waiting: usize = 0;
        let mut keys: Vec<Distance> = Vec::new();
        let mut i: usize = 0;
        while i < peers.len()
            invariant
                0 <= i <= peers.len(), keys.len() == i,
                forall|j: int| #![auto] 0 <= j < keys.len() ==> keys@[j].words == [0u64, 0u64, 0u64, j as u64],
                num_waiting == count_waiting(peers@.take(i as int)),
            decreases peers.len() - i,
        {
            proof {
                lemma_count_bounds(peers@.take(i as int));
                assert(peers@.take(i as int + 1).drop_last() =~= peers@.take(i as int));
                assert(peers@.take(i as int + 1).last() == peers@[i as int]);
            }
            keys.push(Distance { words: [0, 0, 0, i as u64] });
            if let PeerState::Waiting(_) = peers[i] { num_waiting += 1; }
            i += 1;
        }
        proof {
            assert(peers@.take(peers.len() as int) =~= peers@);
            assert forall|a: int, b: int| 0 <= a < b < keys.len()
                implies distance_lt(#[trigger] keys@[a], #[trigger] keys@[b]) by {};
        }
        let ghost initial = State { keys: keys@, peers: peers@, num_waiting: num_waiting as nat,
            finished, k: k as nat, alpha: alpha as nat, stalled, no_progress: 0 };
        Lookup { peers, keys, num_waiting, finished, k, alpha, stalled, no_progress: 0,
            initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }

    /// Upstream takes the first K_VALUE=20 inputs before sorting/deduplication,
    /// independently of the configured requested result count.
    pub fn with_config(input: Vec<Distance>, k: usize, alpha: usize) -> (s: Self)
        requires k > 0, alpha > 0,
        ensures s.inv(), s.k == k, s.alpha == alpha, !s.finished, !s.stalled,
            s.no_progress == 0, s.num_waiting == 0, s.log@.len() == 0,
            s.keys@ == seed_keys(input@),
            forall|key: Distance| s.keys@.contains(key) ==
                input@.take(if input.len() < 20 { input.len() as int } else { 20 }).contains(key),
            forall|i: int| 0 <= i < s.peers.len() ==> s.peers@[i] == PeerState::NotContacted,
    {
        let mut keys = Vec::new();
        let mut peers = Vec::new();
        let limit = if input.len() < 20 { input.len() } else { 20 };
        let mut i = 0usize;
        while i < limit
            invariant
                i <= limit <= input.len(), limit <= 20,
                limit == if input.len() < 20 { input.len() } else { 20 },
                keys@ == seed_prefix(input@.take(i as int)),
                ordered(keys@), keys.len() == peers.len(),
                count_waiting(peers@) == 0,
                forall|j: int| 0 <= j < peers.len() ==> peers@[j] == PeerState::NotContacted,
            decreases limit - i,
        {
            let ghost before = peers@;
            let ghost before_keys = keys@;
            let (_, _) = insert_candidate(&mut keys, &mut peers, input[i]);
            proof {
                assert(input@.take(i as int + 1).drop_last() =~= input@.take(i as int));
                assert(input@.take(i as int + 1).last() == input@[i as int]);
                lemma_slot_exists(before_keys, input@[i as int]);
                assert forall|j: int| 0 <= j < peers.len() implies peers@[j] == PeerState::NotContacted by {
                    if before_keys.contains(input@[i as int]) {
                        assert(peers@ == before);
                    } else {
                        let at = slot(before_keys, input@[i as int]);
                        if j < at { assert(peers@[j] == before[j]); }
                        else if j == at { assert(peers@[j] == PeerState::NotContacted); }
                        else { assert(peers@[j] == before[j - 1]); }
                    }
                }
            }
            i += 1;
        }
        proof { lemma_seed(input@.take(limit as int)); }
        let ghost initial = State { keys: keys@, peers: peers@, num_waiting: 0, finished: false,
            k: k as nat, alpha: alpha as nat, stalled: false, no_progress: 0 };
        Lookup { keys, peers, num_waiting: 0, finished: false, k, alpha, stalled: false, no_progress: 0,
            initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }

    proof fn record(&self, pre: State, writes: Seq<Write>, action: Action) -> (log: Seq<Segment>)
        requires
            log_wf(self.initial@, self.log@),
            replay(self.initial@, self.log@) == pre,
            self.state() == apply_writes(pre, writes),
            step(pre, self.state(), action),
        ensures
            wf(self.state()), log_wf(self.initial@, log),
            self.state() == replay(self.initial@, log),
            log == self.log@.push(Segment { writes, action }),
    {
        lemma_replay_wf(self.initial@, self.log@);
        lemma_step_preserves_wf(pre, self.state(), action);
        close(self.initial@, self.log@, writes, action);
        self.log@.push(Segment { writes, action })
    }

    pub fn on_failure(&mut self, peer: Distance) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.k == old(self).k, self.alpha == old(self).alpha,
            self.finished == old(self).finished,
            self.keys@ == old(self).keys@,
            count_uncontacted(self.peers@) == count_uncontacted(old(self).peers@),
            updated == callback_ready(old(self).state(), peer),
            !updated ==> *self == *old(self),
            updated ==> self.state() == marked(old(self).state(), peer, PeerState::Failed),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            old(self).log@.len() <= self.log@.len(),
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if self.finished { return false; }
        let i = find_slot(&self.keys, peer);
        if i == self.keys.len() { return false; }
        if peer.less(&self.keys[i]) { return false; }
        proof { lemma_distance_order(peer, self.keys@[i as int], peer); }
        let ghost pre = self.state();
        let ghost mut writes = Seq::<Write>::empty();
        match self.peers[i] {
            PeerState::Waiting(_) => {
                proof { lemma_waiting_positive(self.peers@, i as int); }
                self.num_waiting -= 1;
                proof {
                    let w = Write::Waiting { count: self.num_waiting as nat };
                    lemma_push_write(pre, writes, w);
                    writes = writes.push(w);
                }
            },
            PeerState::Unresponsive => {},
            _ => return false,
        }
        self.peers.set(i, PeerState::Failed);
        proof {
            let w = Write::Peer { index: i as int, value: PeerState::Failed };
            lemma_push_write(pre, writes, w);
            writes = writes.push(w);
            lemma_marked(pre, peer, PeerState::Failed);
            let log = self.record(pre, writes, Action::Failure { peer });
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
        true
    }

    pub fn on_success(&mut self, peer: Distance, closer: &Vec<Distance>) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.k == old(self).k, self.alpha == old(self).alpha,
            self.finished == old(self).finished,
            updated == callback_ready(old(self).state(), peer),
            !updated ==> *self == *old(self),
            updated ==> self.state() == success_state(old(self).state(), peer, closer@),
            forall|key: Distance| #![auto] self.keys@.contains(key) ==
                (old(self).keys@.contains(key) || (updated && closer@.contains(key))),
            closer.len() == 0 ==> self.keys@ == old(self).keys@
                && count_uncontacted(self.peers@) == count_uncontacted(old(self).peers@),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            old(self).log@.len() <= self.log@.len(),
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if self.finished { return false; }
        let i = find_slot(&self.keys, peer);
        if i == self.keys.len() { return false; }
        if peer.less(&self.keys[i]) { return false; }
        proof { lemma_distance_order(peer, self.keys@[i as int], peer); }
        let ghost pre = self.state();
        let ghost mut writes = Seq::<Write>::empty();
        match self.peers[i] {
            PeerState::Waiting(_) => {
                proof { lemma_waiting_positive(self.peers@, i as int); }
                self.num_waiting -= 1;
                proof {
                    let w = Write::Waiting { count: self.num_waiting as nat };
                    lemma_push_write(pre, writes, w);
                    writes = writes.push(w);
                }
            },
            PeerState::Unresponsive => {},
            _ => return false,
        }
        self.peers.set(i, PeerState::Succeeded);
        proof {
            let w = Write::Peer { index: i as int, value: PeerState::Succeeded };
            lemma_push_write(pre, writes, w);
            writes = writes.push(w);
            lemma_marked(pre, peer, PeerState::Succeeded);
            assert(self.state() == marked(pre, peer, PeerState::Succeeded));
        }
        let ghost base = self.state();
        // The range is frozen once; inserting nearer peers never changes it.
        let range_index = if self.keys.len() >= self.k { self.k - 1 } else { self.keys.len() - 1 };
        let cur_range = self.keys[range_index];
        let mut progress = self.keys.len() < self.k;
        let mut j = 0usize;
        proof { assert(closer@.take(0) =~= Seq::<Distance>::empty()); }
        while j < closer.len()
            invariant
                j <= closer.len(), wf(pre), wf(base), wf(self.state()),
                callback_ready(pre, peer), base == marked(pre, peer, PeerState::Succeeded),
                base.keys.len() > 0, cur_range == response_range(pre),
                self.state() == discovered(base, closer@.take(j as int)),
                progress == made_progress(pre, closer@.take(j as int)),
                self.state() == apply_writes(pre, writes),
                self.initial == old(self).initial, self.log == old(self).log,
                pre == old(self).state(), log_wf(self.initial@, self.log@),
                replay(self.initial@, self.log@) == pre,
            decreases closer.len() - j,
        {
            let key = closer[j];
            let ghost before = self.state();
            let (inserted, Ghost(insert_writes)) = insert_candidate(&mut self.keys, &mut self.peers, key);
            proof {
                lemma_insertion_writes(before, key, insert_writes);
                lemma_append_writes(pre, writes, insert_writes);
                writes = writes + insert_writes;
                lemma_progress_extend(pre, base, closer@.take(j as int), key);
                assert(closer@.take(j as int + 1) =~= closer@.take(j as int).push(key));
                lemma_discovered_push(base, closer@.take(j as int), key);
                assert(self.state() == (State {
                    keys: insert_keys(before.keys, key),
                    peers: insert_peers(before.keys, before.peers, key), ..before
                }));
                assert(self.state() == discovered(base, closer@.take(j as int + 1)));
                lemma_discovered(base, closer@.take(j as int + 1));
            }
            progress = (inserted && key.less(&cur_range)) || progress;
            j += 1;
        }
        proof {
            assert(closer@.take(closer.len() as int) =~= closer@);
            lemma_discovered(base, closer@);
        }
        // Upstream assigns its State enum once. Splitting that assignment into
        // two scalars is recorded in order; Stalled's absent counter is 0.
        let mut next_count = 0usize;
        let next_stalled;
        if self.stalled {
            next_stalled = !progress;
        } else {
            next_count = if progress { 0 } else { self.no_progress + 1 };
            next_stalled = next_count >= self.alpha;
            if next_stalled { next_count = 0; }
        }
        self.no_progress = next_count;
        proof {
            let w = Write::NoProgress { count: next_count as nat };
            lemma_push_write(pre, writes, w);
            writes = writes.push(w);
        }
        self.stalled = next_stalled;
        proof {
            let w = Write::Stalled { stalled: next_stalled };
            lemma_push_write(pre, writes, w);
            writes = writes.push(w);
            assert(self.state() == success_state(pre, peer, closer@));
            let log = self.record(pre, writes, Action::Success { peer, closer: closer@ });
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            lemma_marked(pre, peer, PeerState::Succeeded);
            lemma_discovered(base, closer@);
        }
        true
    }

    /// Exact distance-ordered successful prefix, not the first k known peers.
    pub fn results(&self) -> (out: Vec<Distance>)
        requires self.inv(),
        ensures out@ == result_keys(self.keys@, self.peers@, self.k as nat),
            ordered(out@), out.len() <= self.k,
            out.len() == if count_success(self.peers@) < self.k { count_success(self.peers@) } else { self.k as nat },
    {
        let mut out = Vec::new();
        let mut i = 0usize;
        while i < self.keys.len() && out.len() < self.k
            invariant
                i <= self.keys.len(), self.inv(), out.len() <= self.k,
                out@ == result_keys(self.keys@.take(i as int), self.peers@.take(i as int), self.k as nat),
            decreases self.keys.len() - i,
        {
            proof { lemma_result_extend(self.keys@, self.peers@, i as int, self.k as nat); }
            if let PeerState::Succeeded = self.peers[i] {
                out.push(self.keys[i]);
            }
            i += 1;
        }
        proof {
            if i == self.keys.len() {
                assert(self.keys@.take(i as int) =~= self.keys@);
                assert(self.peers@.take(i as int) =~= self.peers@);
            } else {
                lemma_results_saturated(self.keys@, self.peers@, i as int, self.k as nat);
            }
            lemma_successful_order(self.keys@, self.peers@);
        }
        out
    }

    /// The cached capacity decision is deliberately NOT recomputed after timeout:
    /// upstream can return AtCapacity even after this call freed a waiting slot.
    pub fn next(&mut self, now: u64, peer_timeout: u64) -> (poll: Poll)
        requires old(self).inv(), now as int + peer_timeout as int <= u64::MAX,
        ensures
            self.inv(), self.initial == old(self).initial,
            self.k == old(self).k, self.alpha == old(self).alpha, self.stalled == old(self).stalled,
            self.peers.len() == old(self).peers.len(),
            self.keys@ == old(self).keys@, self.no_progress == old(self).no_progress,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            old(self).log@.len() <= self.log@.len(),
            !old(self).finished && self.finished ==> completion_ready(self.peers@, self.k as nat),
            match poll {
                Poll::Contact(index) => 0 <= index < self.peers.len()
                    && old(self).peers@[index as int] == PeerState::NotContacted
                    && self.peers@[index as int] == PeerState::Waiting((now + peer_timeout) as u64)
                    && count_uncontacted(self.peers@) + 1 == count_uncontacted(old(self).peers@),
                Poll::Finished => self.finished,
                _ => !self.finished,
            },
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if self.finished { return Poll::Finished; }
        let mut result_counter: Option<usize> = Some(0);
        let limit = if self.stalled && self.k > self.alpha { self.k } else { self.alpha };
        let at_capacity = self.num_waiting >= limit;
        let ghost entry_peers = self.peers@;
        let ghost entry_waiting = self.num_waiting;
        let ghost entry_log = self.log@;
        let mut i: usize = 0;
        while i < self.peers.len()
            invariant
                self.inv(), !self.finished,
                now as int + peer_timeout as int <= u64::MAX,
                self.initial == old(self).initial,
                self.k == old(self).k, self.alpha == old(self).alpha, self.stalled == old(self).stalled,
                self.peers.len() == entry_peers.len(), entry_peers == old(self).peers@,
                self.keys@ == old(self).keys@, self.no_progress == old(self).no_progress,
                count_uncontacted(self.peers@) == count_uncontacted(entry_peers),
                entry_log == old(self).log@,
                entry_log.len() <= self.log@.len(),
                self.log@.take(entry_log.len() as int) == entry_log,
                0 <= i <= self.peers.len(),
                self.num_waiting <= entry_waiting,
                limit == self.capacity(), at_capacity == (entry_waiting >= limit),
                forall|j: int| #![auto] i <= j < self.peers.len() ==> self.peers@[j] == entry_peers[j],
                forall|j: int| 0 <= j < i ==> self.peers@[j] != PeerState::NotContacted,
                match result_counter {
                    Some(cnt) => cnt == count_success(self.peers@.take(i as int))
                        && cnt < self.k
                        && (forall|j: int| #![auto] 0 <= j < i ==> resolved(self.peers@[j])),
                    None => true,
                },
            decreases self.peers.len() - i,
        {
            let ghost pre = self.state();
            let ghost previous_log = self.log@;
            match self.peers[i] {
                PeerState::Waiting(timeout) => {
                    if now >= timeout {
                        proof { lemma_waiting_positive(self.peers@, i as int); }
                        self.num_waiting -= 1;
                        let ghost writes = seq![Write::Waiting { count: self.num_waiting as nat }];
                        self.peers.set(i, PeerState::Unresponsive);
                        let ghost writes = writes.push(Write::Peer { index: i as int, value: PeerState::Unresponsive });
                        proof {
                            lemma_count_update(pre.peers, i as int, PeerState::Unresponsive);
                            lemma_single_write(pre, Write::Waiting { count: self.num_waiting as nat });
                            lemma_push_write(pre, seq![Write::Waiting { count: self.num_waiting as nat }],
                                Write::Peer { index: i as int, value: PeerState::Unresponsive });
                            let log = self.record(pre, writes, Action::Timeout { index: i as int, now });
                            self.log = Ghost(log);
                            assert(self.peers@.take(i as int) =~= pre.peers.take(i as int));
                        }
                    } else if at_capacity {
                        return Poll::AtCapacity;
                    } else {
                        result_counter = None;
                    }
                },
                PeerState::Succeeded => {
                    if let Some(cnt) = result_counter {
                        proof {
                            lemma_count_bounds(self.peers@.take(i as int));
                            lemma_prefix_extend(self.peers@, i as int);
                        }
                        let cnt = cnt + 1;
                        result_counter = Some(cnt);
                        if cnt >= self.k {
                            proof {
                                assert forall|j: int| #![auto] 0 <= j < i + 1 implies resolved(self.peers@[j]) by {};
                                assert(completion_ready(self.peers@, self.k as nat)) by {
                                    assert(count_success(self.peers@.take(i as int + 1)) >= self.k);
                                }
                            }
                            self.finished = true;
                            proof {
                                lemma_single_write(pre, Write::Finished);
                                let log = self.record(pre, seq![Write::Finished], Action::Complete);
                                self.log = Ghost(log);
                                assert(self.log@.take(entry_log.len() as int) =~= previous_log.take(entry_log.len() as int));
                            }
                            return Poll::Finished;
                        }
                    }
                },
                PeerState::NotContacted => {
                    if !at_capacity {
                        let timeout = now + peer_timeout;
                        self.peers.set(i, PeerState::Waiting(timeout));
                        let ghost writes = seq![Write::Peer { index: i as int, value: PeerState::Waiting(timeout) }];
                        proof {
                            lemma_count_bounds(pre.peers);
                            lemma_count_update(pre.peers, i as int, PeerState::Waiting(timeout));
                            lemma_count_bounds(self.peers@);
                        }
                        self.num_waiting += 1;
                        let ghost writes = writes.push(Write::Waiting { count: self.num_waiting as nat });
                        proof {
                            lemma_single_write(pre, Write::Peer { index: i as int, value: PeerState::Waiting(timeout) });
                            lemma_push_write(pre, seq![Write::Peer { index: i as int, value: PeerState::Waiting(timeout) }],
                                Write::Waiting { count: self.num_waiting as nat });
                            let log = self.record(pre, writes, Action::Contact { index: i as int, now, timeout: peer_timeout });
                            self.log = Ghost(log);
                            assert(self.log@.take(entry_log.len() as int) =~= previous_log.take(entry_log.len() as int));
                        }
                        return Poll::Contact(i);
                    } else {
                        return Poll::AtCapacity;
                    }
                },
                PeerState::Unresponsive | PeerState::Failed => {},
            }
            proof {
                lemma_prefix_extend(self.peers@, i as int);
                assert(self.log@.take(entry_log.len() as int) =~= previous_log.take(entry_log.len() as int));
            }
            i += 1;
        }
        if self.num_waiting > 0 {
            Poll::Waiting
        } else {
            proof {
                assert forall|j: int| #![auto] 0 <= j < self.peers.len() implies resolved(self.peers@[j]) by {
                    if waiting(self.peers@[j]) { lemma_waiting_positive(self.peers@, j); }
                };
            }
            let ghost pre = self.state();
            let ghost previous_log = self.log@;
            self.finished = true;
            proof {
                lemma_single_write(pre, Write::Finished);
                let log = self.record(pre, seq![Write::Finished], Action::Complete);
                self.log = Ghost(log);
                assert(self.log@.take(entry_log.len() as int) =~= previous_log.take(entry_log.len() as int));
            }
            Poll::Finished
        }
    }

    pub fn finish(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.finished, self.peers@ == old(self).peers@,
            self.keys@ == old(self).keys@, self.initial == old(self).initial,
            self.k == old(self).k, self.alpha == old(self).alpha,
            self.stalled == old(self).stalled, self.no_progress == old(self).no_progress,
            self.log@ == old(self).log@.push(Segment { writes: seq![Write::Finished], action: Action::Cancel }),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            old(self).log@.len() <= self.log@.len(),
    {
        let ghost pre = self.state();
        self.finished = true;
        proof {
            lemma_single_write(pre, Write::Finished);
            let log = self.record(pre, seq![Write::Finished], Action::Cancel);
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }

    pub proof fn certificate(&self)
        requires self.inv(),
        ensures is_behavior(self.initial@, self.log@),
    {
        theorem_log_refines(self.initial@, self.log@);
    }
}

} // verus!
