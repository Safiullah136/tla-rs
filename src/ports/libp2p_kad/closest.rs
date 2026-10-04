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

//! Scan port of rust-libp2p 4c083786, closest.rs:304-387,414-422.
//! Transformations: ordered map values -> rank-indexed Vec; Instant/Duration ->
//! checked u64 ticks; borrowed PeerId output -> rank. The scan's branch order,
//! cached capacity decision and field-write order are preserved. Construction
//! from a snapshot is an adapter, not a port of upstream with_config/on_success.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub enum Poll { Contact(usize), Waiting, AtCapacity, Finished }

pub struct Lookup {
    pub peers: Vec<PeerState>,
    pub num_waiting: usize,
    pub finished: bool,
    pub k: usize,
    pub alpha: usize,
    pub stalled: bool,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}

impl Lookup {
    pub open spec fn state(self) -> State {
        State { peers: self.peers@, num_waiting: self.num_waiting as nat, finished: self.finished }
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

    pub fn from_snapshot(peers: Vec<PeerState>, k: usize, alpha: usize, stalled: bool, finished: bool) -> (s: Self)
        requires k > 0, alpha > 0,
        ensures
            s.inv(), s.peers@ == peers@, s.k == k, s.alpha == alpha,
            s.stalled == stalled, s.finished == finished, s.log@.len() == 0,
    {
        let mut num_waiting: usize = 0;
        let mut i: usize = 0;
        while i < peers.len()
            invariant
                0 <= i <= peers.len(),
                num_waiting == count_waiting(peers@.take(i as int)),
            decreases peers.len() - i,
        {
            proof {
                lemma_count_bounds(peers@.take(i as int));
                assert(peers@.take(i as int + 1).drop_last() =~= peers@.take(i as int));
                assert(peers@.take(i as int + 1).last() == peers@[i as int]);
            }
            if let PeerState::Waiting(_) = peers[i] { num_waiting += 1; }
            i += 1;
        }
        proof { assert(peers@.take(peers.len() as int) =~= peers@); }
        let ghost initial = State { peers: peers@, num_waiting: num_waiting as nat, finished };
        Lookup { peers, num_waiting, finished, k, alpha, stalled,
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

    /// The cached capacity decision is deliberately NOT recomputed after timeout:
    /// upstream can return AtCapacity even after this call freed a waiting slot.
    pub fn next(&mut self, now: u64, peer_timeout: u64) -> (poll: Poll)
        requires old(self).inv(), now as int + peer_timeout as int <= u64::MAX,
        ensures
            self.inv(), self.initial == old(self).initial,
            self.k == old(self).k, self.alpha == old(self).alpha, self.stalled == old(self).stalled,
            self.peers.len() == old(self).peers.len(),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            !old(self).finished && self.finished ==> completion_ready(self.peers@, self.k as nat),
            match poll {
                Poll::Contact(index) => 0 <= index < self.peers.len()
                    && old(self).peers@[index as int] == PeerState::NotContacted
                    && self.peers@[index as int] == PeerState::Waiting((now + peer_timeout) as u64),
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
                entry_log == old(self).log@,
                entry_log.len() <= self.log@.len(),
                self.log@.take(entry_log.len() as int) == entry_log,
                0 <= i <= self.peers.len(),
                self.num_waiting <= entry_waiting,
                limit == self.capacity(), at_capacity == (entry_waiting >= limit),
                forall|j: int| i <= j < self.peers.len() ==> self.peers@[j] == entry_peers[j],
                forall|j: int| 0 <= j < i ==> self.peers@[j] != PeerState::NotContacted,
                match result_counter {
                    Some(cnt) => cnt == count_success(self.peers@.take(i as int))
                        && cnt < self.k
                        && (forall|j: int| 0 <= j < i ==> resolved(self.peers@[j])),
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
                                assert forall|j: int| 0 <= j < i + 1 implies resolved(self.peers@[j]) by {};
                                assert(completion_ready(self.peers@, self.k as nat)) by {
                                    assert(count_success(self.peers@.take(i as int + 1)) >= self.k);
                                }
                            }
                            self.finished = true;
                            proof {
                                lemma_single_write(pre, Write::Finished);
                                let log = self.record(pre, seq![Write::Finished], Action::Complete { k: self.k as nat });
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
                            let log = self.record(pre, writes, Action::Contact { index: i as int, now, timeout: peer_timeout, capacity: limit as nat });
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
                assert forall|j: int| 0 <= j < self.peers.len() implies resolved(self.peers@[j]) by {
                    if waiting(self.peers@[j]) { lemma_waiting_positive(self.peers@, j); }
                };
            }
            let ghost pre = self.state();
            let ghost previous_log = self.log@;
            self.finished = true;
            proof {
                lemma_single_write(pre, Write::Finished);
                let log = self.record(pre, seq![Write::Finished], Action::Complete { k: self.k as nat });
                self.log = Ghost(log);
                assert(self.log@.take(entry_log.len() as int) =~= previous_log.take(entry_log.len() as int));
            }
            Poll::Finished
        }
    }

    pub fn finish(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.finished, self.peers@ == old(self).peers@,
    {
        let ghost pre = self.state();
        self.finished = true;
        proof {
            lemma_single_write(pre, Write::Finished);
            let log = self.record(pre, seq![Write::Finished], Action::Cancel);
            self.log = Ghost(log);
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
