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

//! Fixed-peer iterator port of rust-libp2p 4c083786, query/peers/fixed.rs.
//! The hash map is a first-contact-ordered vector; backlog order is unchanged.
//! `Poll::Contact(i)` names the immutable input position `backlog[i]`, including
//! positions preceding duplicates. Result order is first-contact order (upstream
//! hash iteration order is unspecified). Finishing retains the latent waiting
//! count, which upstream hides in its Finished enum variant.
use vstd::prelude::*;
use super::closest::Poll;
use super::model::Distance;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status { Waiting, Failed, Succeeded }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub key: Distance,
    pub input_index: usize,
    pub status: Status,
}

pub struct State {
    pub backlog: Seq<Distance>,
    pub cursor: nat,
    pub peers: Seq<Entry>,
    pub num_waiting: nat,
    pub parallelism: nat,
    pub finished: bool,
}

pub enum Action {
    Skip,
    Contact,
    Success { index: int },
    Failure { index: int },
    Exhaust,
    Finish,
}

pub enum Write {
    Cursor { value: nat },
    Waiting { value: nat },
    Insert { entry: Entry },
    Peer { index: int, status: Status },
    Finished,
}

pub struct Segment {
    pub writes: Seq<Write>,
    pub action: Action,
}

pub open spec fn waiting_count(peers: Seq<Entry>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 } else {
        waiting_count(peers.drop_last()) + if peers.last().status == Status::Waiting { 1nat } else { 0nat }
    }
}

pub open spec fn has_key(peers: Seq<Entry>, key: Distance) -> bool {
    exists|i: int| 0 <= i < peers.len() && #[trigger] peers[i].key == key
}

pub open spec fn wf(s: State) -> bool {
    &&& s.parallelism > 0
    &&& s.cursor <= s.backlog.len()
    &&& s.backlog.len() <= usize::MAX
    &&& s.num_waiting == waiting_count(s.peers)
    &&& s.num_waiting <= s.parallelism
    &&& forall|i: int| #![auto] 0 <= i < s.peers.len() ==>
        s.peers[i].input_index < s.cursor
        && s.peers[i].key == s.backlog[s.peers[i].input_index as int]
    &&& forall|i: int, j: int| #![auto] 0 <= i < j < s.peers.len() ==>
        s.peers[i].key != s.peers[j].key
        && s.peers[i].input_index < s.peers[j].input_index
    &&& forall|i: int| #![auto] 0 <= i < s.cursor ==> has_key(s.peers, s.backlog[i])
}

pub open spec fn apply_write(s: State, write: Write) -> State {
    match write {
        Write::Cursor { value } => State { cursor: value, ..s },
        Write::Waiting { value } => State { num_waiting: value, ..s },
        Write::Insert { entry } => State { peers: s.peers.push(entry), ..s },
        Write::Peer { index, status } => State {
            peers: s.peers.update(index, Entry { status, ..s.peers[index] }), ..s
        },
        Write::Finished => State { finished: true, ..s },
    }
}

pub open spec fn apply_writes(s: State, writes: Seq<Write>) -> State
    decreases writes.len(),
{
    if writes.len() == 0 { s }
    else { apply_write(apply_writes(s, writes.drop_last()), writes.last()) }
}

pub open spec fn step(pre: State, post: State, action: Action) -> bool {
    &&& post.backlog == pre.backlog
    &&& post.parallelism == pre.parallelism
    &&& match action {
        Action::Skip => {
            &&& !pre.finished
            &&& pre.num_waiting < pre.parallelism
            &&& pre.cursor < pre.backlog.len()
            &&& has_key(pre.peers, pre.backlog[pre.cursor as int])
            &&& post.cursor == pre.cursor + 1
            &&& post.peers == pre.peers
            &&& post.num_waiting == pre.num_waiting
            &&& !post.finished
        },
        Action::Contact => {
            &&& !pre.finished
            &&& pre.num_waiting < pre.parallelism
            &&& pre.cursor < pre.backlog.len()
            &&& !has_key(pre.peers, pre.backlog[pre.cursor as int])
            &&& post.cursor == pre.cursor + 1
            &&& post.peers == pre.peers.push(Entry {
                key: pre.backlog[pre.cursor as int], input_index: pre.cursor as usize,
                status: Status::Waiting,
            })
            &&& post.num_waiting == pre.num_waiting + 1
            &&& !post.finished
        },
        Action::Success { index } | Action::Failure { index } => {
            &&& !pre.finished
            &&& 0 <= index < pre.peers.len()
            &&& pre.peers[index].status == Status::Waiting
            &&& pre.num_waiting > 0
            &&& post.cursor == pre.cursor
            &&& post.peers == pre.peers.update(index, Entry {
                status: if matches!(action, Action::Success { .. }) { Status::Succeeded } else { Status::Failed },
                ..pre.peers[index]
            })
            &&& post.num_waiting + 1 == pre.num_waiting
            &&& !post.finished
        },
        Action::Exhaust => {
            &&& !pre.finished
            &&& pre.cursor == pre.backlog.len()
            &&& pre.num_waiting == 0
            &&& post == State { finished: true, ..pre }
        },
        Action::Finish => post == State { finished: true, ..pre },
    }
}

pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial }
    else { apply_writes(replay(initial, log.drop_last()), log.last().writes) }
}

pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) } else {
        let pre = replay(initial, log.drop_last());
        log_wf(initial, log.drop_last())
            && step(pre, apply_writes(pre, log.last().writes), log.last().action)
    }
}

pub proof fn lemma_count_bounds(peers: Seq<Entry>)
    ensures waiting_count(peers) <= peers.len(),
    decreases peers.len(),
{
    if peers.len() > 0 { lemma_count_bounds(peers.drop_last()); }
}

pub proof fn lemma_count_update(peers: Seq<Entry>, index: int, status: Status)
    requires 0 <= index < peers.len(),
    ensures waiting_count(peers.update(index, Entry { status, ..peers[index] })) as int
        == waiting_count(peers) as int
            - (if peers[index].status == Status::Waiting { 1int } else { 0int })
            + (if status == Status::Waiting { 1int } else { 0int }),
    decreases peers.len(),
{
    let changed = peers.update(index, Entry { status, ..peers[index] });
    if index == peers.len() - 1 {
        assert(changed.drop_last() =~= peers.drop_last());
    } else {
        assert(changed.drop_last() =~= peers.drop_last().update(index, Entry { status, ..peers[index] }));
        lemma_count_update(peers.drop_last(), index, status);
    }
}

pub proof fn lemma_step_preserves_wf(pre: State, post: State, action: Action)
    requires wf(pre), step(pre, post, action),
    ensures wf(post),
{
    match action {
        Action::Contact => {
            assert(post.peers.drop_last() =~= pre.peers);
            assert forall|i: int| #![auto] 0 <= i < post.cursor implies has_key(post.peers, post.backlog[i]) by {
                if i < pre.cursor {
                    let j = choose|j: int| #![auto] 0 <= j < pre.peers.len() && pre.peers[j].key == pre.backlog[i];
                    assert(post.peers[j].key == post.backlog[i]);
                } else { assert(post.peers[pre.peers.len() as int].key == post.backlog[i]); }
            }
        },
        Action::Skip => {},
        Action::Success { index } | Action::Failure { index } => {
            let status = if matches!(action, Action::Success { .. }) { Status::Succeeded } else { Status::Failed };
            lemma_count_update(pre.peers, index, status);
            assert forall|i: int| #![auto] 0 <= i < post.cursor implies has_key(post.peers, post.backlog[i]) by {
                let j = choose|j: int| #![auto] 0 <= j < pre.peers.len() && pre.peers[j].key == pre.backlog[i];
                assert(post.peers[j].key == post.backlog[i]);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_push_write(s: State, writes: Seq<Write>, write: Write)
    ensures apply_writes(s, writes.push(write)) == apply_write(apply_writes(s, writes), write),
{
    assert(writes.push(write).drop_last() =~= writes);
}

pub proof fn lemma_replay_wf(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures wf(replay(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_replay_wf(initial, log.drop_last());
        lemma_step_preserves_wf(replay(initial, log.drop_last()), replay(initial, log), log.last().action);
    }
}

pub proof fn lemma_prefix(initial: State, log: Seq<Segment>, end: int)
    requires log_wf(initial, log), 0 <= end <= log.len(),
    ensures log_wf(initial, log.take(end)),
    decreases log.len(),
{
    if end == log.len() { assert(log.take(end) =~= log); }
    else {
        assert(log.drop_last().take(end) =~= log.take(end));
        lemma_prefix(initial, log.drop_last(), end);
    }
}

pub open spec fn behavior(initial: State, log: Seq<Segment>) -> Seq<State> {
    Seq::new(log.len() + 1, |i: int| replay(initial, log.take(i)))
}

pub proof fn theorem_log_refines(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures
        behavior(initial, log)[0] == initial,
        forall|i: int| 0 <= i < log.len() ==>
            step(#[trigger] behavior(initial, log)[i], behavior(initial, log)[i + 1], log[i].action),
        forall|i: int| 0 <= i <= log.len() ==> wf(#[trigger] behavior(initial, log)[i]),
{
    assert(log.take(0) =~= Seq::<Segment>::empty());
    assert forall|i: int| 0 <= i < log.len() implies
        step(#[trigger] behavior(initial, log)[i], behavior(initial, log)[i + 1], log[i].action) by {
        lemma_prefix(initial, log, i + 1);
        assert(log.take(i + 1).drop_last() =~= log.take(i));
        assert(log.take(i + 1).last() == log[i]);
    }
    assert forall|i: int| 0 <= i <= log.len() implies wf(#[trigger] behavior(initial, log)[i]) by {
        lemma_prefix(initial, log, i);
        lemma_replay_wf(initial, log.take(i));
    }
}

pub open spec fn successful(peers: Seq<Entry>) -> Seq<Distance>
    decreases peers.len(),
{
    if peers.len() == 0 { Seq::empty() }
    else if peers.last().status == Status::Succeeded { successful(peers.drop_last()).push(peers.last().key) }
    else { successful(peers.drop_last()) }
}

pub proof fn lemma_successful_membership(peers: Seq<Entry>, key: Distance)
    ensures successful(peers).contains(key) <==>
        exists|i: int| #![auto] 0 <= i < peers.len() && peers[i].key == key && peers[i].status == Status::Succeeded,
    decreases peers.len(),
{
    if peers.len() > 0 {
        let previous = peers.drop_last();
        let prev_results = successful(previous);
        let all = successful(peers);
        lemma_successful_membership(previous, key);
        if peers.last().status == Status::Succeeded {
            assert(all == prev_results.push(peers.last().key));
            assert(all.drop_last() =~= prev_results);
            super::model::lemma_contains_drop_last(all, key);
            assert(all.contains(key) == (prev_results.contains(key) || peers.last().key == key));
        } else { assert(all == prev_results); }
        if all.contains(key) {
            if prev_results.contains(key) {
                let i = choose|i: int| #![auto] 0 <= i < previous.len()
                    && previous[i].key == key && previous[i].status == Status::Succeeded;
                assert(0 <= i < peers.len() && peers[i].key == key && peers[i].status == Status::Succeeded);
            } else {
                let last = peers.len() as int - 1;
                assert(0 <= last < peers.len() && peers[last].key == key && peers[last].status == Status::Succeeded);
            }
        }
        if exists|i: int| #![auto] 0 <= i < peers.len() && peers[i].key == key && peers[i].status == Status::Succeeded {
            let i = choose|i: int| #![auto] 0 <= i < peers.len() && peers[i].key == key && peers[i].status == Status::Succeeded;
            if i < peers.len() - 1 {
                assert(previous[i].key == key && previous[i].status == Status::Succeeded);
                assert(prev_results.contains(key));
            } else {
                assert(peers.last().key == key && peers.last().status == Status::Succeeded);
                assert(all.contains(key));
            }
        }
    }
}

pub proof fn lemma_successful_unique(peers: Seq<Entry>)
    requires forall|i: int, j: int| #![auto] 0 <= i < j < peers.len() ==> peers[i].key != peers[j].key,
    ensures successful(peers).no_duplicates(),
    decreases peers.len(),
{
    if peers.len() > 0 {
        lemma_successful_unique(peers.drop_last());
        lemma_successful_membership(peers.drop_last(), peers.last().key);
        assert(!successful(peers.drop_last()).contains(peers.last().key));
    }
}

pub struct Fixed {
    pub backlog: Vec<Distance>,
    pub cursor: usize,
    pub peers: Vec<Entry>,
    pub num_waiting: usize,
    pub parallelism: usize,
    pub finished: bool,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}

impl Fixed {
    pub open spec fn state(self) -> State {
        State { backlog: self.backlog@, cursor: self.cursor as nat, peers: self.peers@,
            num_waiting: self.num_waiting as nat, parallelism: self.parallelism as nat,
            finished: self.finished }
    }

    pub open spec fn inv(self) -> bool {
        wf(self.state()) && log_wf(self.initial@, self.log@)
            && self.state() == replay(self.initial@, self.log@)
    }

    pub fn new(backlog: Vec<Distance>, parallelism: usize) -> (s: Self)
        requires parallelism > 0,
        ensures s.inv(), s.backlog@ == backlog@, s.cursor == 0,
            s.peers@.len() == 0, s.num_waiting == 0, !s.finished,
            s.parallelism == parallelism, s.log@.len() == 0,
    {
        let backlog_len = backlog.len();
        let ghost initial = State { backlog: backlog@, cursor: 0, peers: Seq::empty(),
            num_waiting: 0, parallelism: parallelism as nat, finished: false };
        proof {
            assert(initial.backlog.len() == backlog_len);
            assert(wf(initial));
        }
        Fixed { backlog, cursor: 0, peers: Vec::new(), num_waiting: 0,
            parallelism, finished: false, initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }

    proof fn record(&self, pre: State, writes: Seq<Write>, action: Action) -> (log: Seq<Segment>)
        requires log_wf(self.initial@, self.log@), replay(self.initial@, self.log@) == pre,
            self.state() == apply_writes(pre, writes), step(pre, self.state(), action),
        ensures wf(self.state()), log_wf(self.initial@, log),
            replay(self.initial@, log) == self.state(),
            log == self.log@.push(Segment { writes, action }),
    {
        lemma_replay_wf(self.initial@, self.log@);
        lemma_step_preserves_wf(pre, self.state(), action);
        let log = self.log@.push(Segment { writes, action });
        assert(log.drop_last() =~= self.log@);
        log
    }

    fn find(&self, key: Distance) -> (found: Option<usize>)
        ensures match found {
            Some(i) => i < self.peers.len() && self.peers@[i as int].key == key,
            None => !has_key(self.peers@, key),
        },
    {
        let mut i = 0;
        while i < self.peers.len()
            invariant 0 <= i <= self.peers.len(),
                forall|j: int| #![auto] 0 <= j < i ==> self.peers@[j].key != key,
            decreases self.peers.len() - i,
        {
            if self.peers[i].key.equal(&key) { return Some(i); }
            i += 1;
        }
        None
    }

    pub fn next(&mut self) -> (poll: Poll)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.backlog@ == old(self).backlog@, self.parallelism == old(self).parallelism,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            self.cursor >= old(self).cursor,
            !matches!(poll, Poll::Contact(_)) ==> self.peers@ == old(self).peers@,
            match poll {
                Poll::Contact(i) => i < self.backlog.len() && i + 1 == self.cursor
                    && !has_key(old(self).peers@, self.backlog@[i as int])
                    && self.peers@ == old(self).peers@.push(Entry {
                        key: self.backlog@[i as int], input_index: i, status: Status::Waiting,
                    }) && self.num_waiting == old(self).num_waiting + 1 && !self.finished,
                Poll::AtCapacity => self.state() == old(self).state()
                    && !self.finished && self.num_waiting >= self.parallelism,
                Poll::Waiting => !self.finished && self.cursor == self.backlog.len()
                    && self.num_waiting > 0 && self.num_waiting < self.parallelism,
                Poll::Finished => self.finished && (old(self).finished ||
                    self.cursor == self.backlog.len() && self.num_waiting == 0),
            },
            old(self).finished ==> self.state() == old(self).state(),
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if self.finished { return Poll::Finished; }
        if self.num_waiting >= self.parallelism { return Poll::AtCapacity; }
        while self.cursor < self.backlog.len()
            invariant self.inv(), !self.finished, self.num_waiting < self.parallelism,
                self.initial == old(self).initial, self.backlog@ == old(self).backlog@,
                self.parallelism == old(self).parallelism,
                self.peers@ == old(self).peers@, self.num_waiting == old(self).num_waiting,
                old(self).cursor <= self.cursor <= self.backlog.len(),
                old(self).log@.len() <= self.log@.len(),
                self.log@.take(old(self).log@.len() as int) == old(self).log@,
            decreases self.backlog.len() - self.cursor,
        {
            let ghost pre = self.state();
            let ghost previous_log = self.log@;
            let index = self.cursor;
            let key = self.backlog[index];
            self.cursor += 1;
            let ghost cursor_writes = seq![Write::Cursor { value: self.cursor as nat }];
            match self.find(key) {
                Some(_) => {
                    proof {
                        lemma_push_write(pre, Seq::empty(), Write::Cursor { value: self.cursor as nat });
                        let log = self.record(pre, cursor_writes, Action::Skip);
                        self.log = Ghost(log);
                        assert(self.log@.take(old(self).log@.len() as int) =~= previous_log.take(old(self).log@.len() as int));
                    }
                },
                None => {
                    self.num_waiting += 1;
                    let ghost waiting_writes = cursor_writes.push(Write::Waiting { value: self.num_waiting as nat });
                    let entry = Entry { key, input_index: index, status: Status::Waiting };
                    self.peers.push(entry);
                    let ghost writes = waiting_writes.push(Write::Insert { entry });
                    proof {
                        lemma_push_write(pre, Seq::empty(), Write::Cursor { value: self.cursor as nat });
                        lemma_push_write(pre, cursor_writes, Write::Waiting { value: self.num_waiting as nat });
                        lemma_push_write(pre, waiting_writes, Write::Insert { entry });
                        let log = self.record(pre, writes, Action::Contact);
                        self.log = Ghost(log);
                        assert(self.log@.take(old(self).log@.len() as int) =~= previous_log.take(old(self).log@.len() as int));
                    }
                    return Poll::Contact(index);
                },
            }
        }
        if self.num_waiting == 0 {
            let ghost pre = self.state();
            let ghost previous_log = self.log@;
            self.finished = true;
            proof {
                lemma_push_write(pre, Seq::empty(), Write::Finished);
                let log = self.record(pre, seq![Write::Finished], Action::Exhaust);
                self.log = Ghost(log);
                assert(self.log@.take(old(self).log@.len() as int) =~= previous_log.take(old(self).log@.len() as int));
            }
            Poll::Finished
        } else { Poll::Waiting }
    }

    fn callback(&mut self, key: Distance, success: bool) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.backlog@ == old(self).backlog@, self.cursor == old(self).cursor,
            self.parallelism == old(self).parallelism, self.finished == old(self).finished,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            updated <==> !old(self).finished && exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key && old(self).peers@[i].status == Status::Waiting,
            !updated ==> self.state() == old(self).state(),
            updated ==> exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key
                && self.peers@ == old(self).peers@.update(i, Entry {
                    status: if success { Status::Succeeded } else { Status::Failed }, ..old(self).peers@[i]
                }) && self.num_waiting + 1 == old(self).num_waiting,
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if self.finished { return false; }
        if let Some(index) = self.find(key) {
            if matches!(self.peers[index].status, Status::Waiting) {
                let ghost pre = self.state();
                let status = if success { Status::Succeeded } else { Status::Failed };
                let entry = self.peers[index];
                self.peers.set(index, Entry { status, ..entry });
                let ghost writes = seq![Write::Peer { index: index as int, status }];
                proof { lemma_count_update(pre.peers, index as int, status); }
                self.num_waiting -= 1;
                let ghost writes = writes.push(Write::Waiting { value: self.num_waiting as nat });
                proof {
                    lemma_push_write(pre, Seq::empty(), Write::Peer { index: index as int, status });
                    lemma_push_write(pre, seq![Write::Peer { index: index as int, status }],
                        Write::Waiting { value: self.num_waiting as nat });
                    let log = self.record(pre, writes,
                        if success { Action::Success { index: index as int } } else { Action::Failure { index: index as int } });
                    self.log = Ghost(log);
                    assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
                }
                return true;
            }
        }
        false
    }

    pub fn on_success(&mut self, key: Distance) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.backlog@ == old(self).backlog@, self.cursor == old(self).cursor,
            self.parallelism == old(self).parallelism, self.finished == old(self).finished,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            updated <==> !old(self).finished && exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key && old(self).peers@[i].status == Status::Waiting,
            !updated ==> self.state() == old(self).state(),
            updated ==> exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key
                && self.peers@ == old(self).peers@.update(i, Entry { status: Status::Succeeded, ..old(self).peers@[i] })
                && self.num_waiting + 1 == old(self).num_waiting,
    { self.callback(key, true) }

    pub fn on_failure(&mut self, key: Distance) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.backlog@ == old(self).backlog@, self.cursor == old(self).cursor,
            self.parallelism == old(self).parallelism, self.finished == old(self).finished,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            updated <==> !old(self).finished && exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key && old(self).peers@[i].status == Status::Waiting,
            !updated ==> self.state() == old(self).state(),
            updated ==> exists|i: int| #![auto] 0 <= i < old(self).peers.len()
                && old(self).peers@[i].key == key
                && self.peers@ == old(self).peers@.update(i, Entry { status: Status::Failed, ..old(self).peers@[i] })
                && self.num_waiting + 1 == old(self).num_waiting,
    { self.callback(key, false) }

    pub fn finish(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            self.state() == (State { finished: true, ..old(self).state() }),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
    {
        let ghost pre = self.state();
        if !self.finished {
            self.finished = true;
            proof {
                lemma_push_write(pre, Seq::empty(), Write::Finished);
                let log = self.record(pre, seq![Write::Finished], Action::Finish);
                self.log = Ghost(log);
                assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            }
        } else { proof { assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@); } }
    }

    pub fn is_finished(&self) -> (finished: bool)
        ensures finished == self.finished,
    { self.finished }

    pub fn results(&self) -> (out: Vec<Distance>)
        requires self.inv(),
        ensures out@ == successful(self.peers@), out@.no_duplicates(),
            forall|key: Distance| out@.contains(key) <==>
                exists|i: int| #![auto] 0 <= i < self.peers.len()
                    && self.peers@[i].key == key && self.peers@[i].status == Status::Succeeded,
    {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.peers.len()
            invariant 0 <= i <= self.peers.len(), out@ == successful(self.peers@.take(i as int)),
            decreases self.peers.len() - i,
        {
            proof {
                assert(self.peers@.take(i as int + 1).drop_last() =~= self.peers@.take(i as int));
                assert(self.peers@.take(i as int + 1).last() == self.peers@[i as int]);
            }
            if matches!(self.peers[i].status, Status::Succeeded) { out.push(self.peers[i].key); }
            i += 1;
        }
        proof {
            lemma_successful_unique(self.peers@);
            assert(self.peers@.take(self.peers.len() as int) =~= self.peers@);
            assert forall|key: Distance| out@.contains(key) <==>
                (exists|j: int| #![auto] 0 <= j < self.peers.len()
                    && self.peers@[j].key == key && self.peers@[j].status == Status::Succeeded) by {
                lemma_successful_membership(self.peers@, key);
            }
        }
        out
    }
}

} // verus!
