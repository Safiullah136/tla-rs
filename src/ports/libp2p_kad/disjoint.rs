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

//! Disjoint lookup composition of rust-libp2p 4c083786, closest/disjoint.rs.
//! HashMap entries become a first-contact-ordered vector. The infinite cycle is
//! a wrapping index, and borrowed peer outputs become stable Distance values.
//! The next-call accumulator uses Finished for upstream's None; a child finish
//! never overwrites a Waiting/AtCapacity accumulator. NonZero configuration is
//! represented by positive-usize preconditions, as in the child port.
//! Each child owns its complete refinement certificate. Callback delivery is
//! recorded only after executing that child's verified callback, not assumed.
//! Composite admission is the OR of those actual results. The response cache
//! is written exactly once per accepted invocation, immediately after the first
//! accepting child; only the owner ever receives the closer-peer list.
//! Result extraction eagerly executes the upstream peekable fold, with vector
//! cursors replacing Peekable; there is deliberately no global k truncation.
use vstd::prelude::*;
use super::closest::{Lookup, Poll};
use super::model::{Distance, distance_lt, count_uncontacted, result_keys, seed_keys, lemma_distance_order};

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Response { Waiting, Succeeded, Failed }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Contact {
    pub key: Distance,
    pub initiated_by: usize,
    pub response: Response,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DisjointPoll { Contact(Distance), Waiting, AtCapacity, Finished }

pub struct Delivery {
    pub path: nat,
    pub peer: Distance,
    pub closer: Seq<Distance>,
    pub success: bool,
    pub updated: bool,
}

/// Admission is the OR of actual child callback results in this invocation,
/// not the result of the first (owning) child alone.
pub open spec fn accepted_suffix(deliveries: Seq<Delivery>, begin: nat) -> bool {
    exists|d: int| #![auto] begin <= d < deliveries.len() && deliveries[d].updated
}

pub proof fn lemma_accepted_push(deliveries: Seq<Delivery>, begin: nat, delivery: Delivery)
    requires begin <= deliveries.len(),
    ensures accepted_suffix(deliveries.push(delivery), begin)
        == (accepted_suffix(deliveries, begin) || delivery.updated),
{
    if accepted_suffix(deliveries, begin) {
        let d = choose|d: int| #![auto] begin <= d < deliveries.len() && deliveries[d].updated;
        assert(deliveries.push(delivery)[d].updated);
    }
    if delivery.updated {
        assert(deliveries.push(delivery)[deliveries.len() as int].updated);
    }
    if accepted_suffix(deliveries.push(delivery), begin) {
        let d = choose|d: int| #![auto] begin <= d < deliveries.push(delivery).len()
            && deliveries.push(delivery)[d].updated;
        if d < deliveries.len() {
            assert(deliveries[d].updated);
        }
    }
}

pub open spec fn advance(index: nat, paths: nat) -> nat {
    if index + 1 == paths { 0 } else { index + 1 }
}

pub open spec fn schedule_cursor(schedule: Seq<nat>, paths: nat) -> nat {
    if schedule.len() == 0 { 0 } else { advance(schedule.last(), paths) }
}

pub open spec fn schedule_wf(schedule: Seq<nat>, paths: nat) -> bool {
    &&& paths > 0
    &&& forall|i: int| #![auto] 0 <= i < schedule.len() ==>
        schedule[i] < paths && schedule[i] == schedule_cursor(schedule.take(i), paths)
}

pub open spec fn cycle_index(start: nat, offset: nat, paths: nat) -> nat {
    if start + offset < paths { start + offset } else { (start + offset - paths) as nat }
}

pub proof fn lemma_cycle_advance(start: nat, offset: nat, paths: nat)
    requires start < paths, offset + 1 < paths,
    ensures advance(cycle_index(start, offset, paths), paths)
        == cycle_index(start, offset + 1, paths),
{}

pub proof fn lemma_schedule_at(schedule: Seq<nat>, paths: nat, start: int, offset: nat)
    requires schedule_wf(schedule, paths), 0 <= start < schedule.len(),
        offset < paths, start + offset < schedule.len(),
    ensures schedule[start + offset] == cycle_index(schedule[start], offset, paths),
    decreases offset,
{
    if offset > 0 {
        lemma_schedule_at(schedule, paths, start, (offset - 1) as nat);
        let last = start + offset;
        assert(schedule.take(last).last() == schedule[last - 1]);
        assert(schedule[last] == advance(schedule[last - 1], paths));
        lemma_cycle_advance(schedule[start], (offset - 1) as nat, paths);
    }
}

/// Any at-most-one-cycle scheduling window visits a path at most once.
pub proof fn theorem_round_robin(schedule: Seq<nat>, paths: nat, start: int, length: nat)
    requires schedule_wf(schedule, paths), 0 <= start < schedule.len(),
        0 < length <= paths, start + length <= schedule.len(),
    ensures forall|i: int, j: int| start <= i < j < start + length ==> schedule[i] != schedule[j],
{
    assert forall|i: int, j: int| start <= i < j < start + length implies schedule[i] != schedule[j] by {
        lemma_schedule_at(schedule, paths, start, (i - start) as nat);
        lemma_schedule_at(schedule, paths, start, (j - start) as nat);
        assert(schedule[i] == cycle_index(schedule[start], (i - start) as nat, paths));
        assert(schedule[j] == cycle_index(schedule[start], (j - start) as nat, paths));
    }
}

pub proof fn lemma_cycle_covers(schedule: Seq<nat>, paths: nat, start: int, path: nat)
    requires schedule_wf(schedule, paths), 0 <= start < schedule.len(),
        start + paths <= schedule.len(), path < paths,
    ensures exists|i: int| start <= i < start + paths && schedule[i] == path,
{
    let offset = if path >= schedule[start] { (path - schedule[start]) as nat }
        else { (paths + path - schedule[start]) as nat };
    assert(offset < paths);
    lemma_schedule_at(schedule, paths, start, offset);
    assert(schedule[start + offset] == path);
}

pub open spec fn contacted(contacts: Seq<Contact>, peer: Distance) -> bool {
    exists|i: int| 0 <= i < contacts.len() && #[trigger] contacts[i].key == peer
}

pub open spec fn authorized(contacts: Seq<Contact>, path: nat, peer: Distance) -> bool {
    exists|i: int| #![auto] 0 <= i < contacts.len() && contacts[i].key == peer && contacts[i].initiated_by == path
}

/// One concrete callback delivery in this invocation's suffix, with the full
/// closer list restricted to the initiating child.
pub open spec fn delivery_at_path(
    deliveries: Seq<Delivery>, begin: nat, contacts: Seq<Contact>, path: int,
    peer: Distance, success: bool, closer: Seq<Distance>,
) -> bool {
    exists|d: int| #![auto] begin <= d < deliveries.len()
        && deliveries[d].path == path && deliveries[d].peer == peer
        && deliveries[d].success == success
        && deliveries[d].closer == if success && authorized(contacts, path as nat, peer) {
            closer
        } else { Seq::empty() }
}

pub proof fn lemma_delivery_prefix(
    before: Seq<Delivery>, after: Seq<Delivery>, begin: nat, contacts: Seq<Contact>,
    path: int, peer: Distance, success: bool, closer: Seq<Distance>,
)
    requires prefix(before, after),
        delivery_at_path(before, begin, contacts, path, peer, success, closer),
    ensures delivery_at_path(after, begin, contacts, path, peer, success, closer),
{
    let d = choose|d: int| #![auto] begin <= d < before.len()
        && before[d].path == path && before[d].peer == peer
        && before[d].success == success
        && before[d].closer == if success && authorized(contacts, path as nat, peer) {
            closer
        } else { Seq::empty() };
    assert(after[d] == before[d]);
}

pub open spec fn knows(seeds: Seq<Distance>, deliveries: Seq<Delivery>, path: nat, key: Distance) -> bool {
    seeds.contains(key) || exists|i: int| #![auto] 0 <= i < deliveries.len()
        && deliveries[i].path == path && deliveries[i].success && deliveries[i].updated
        && deliveries[i].closer.contains(key)
}

pub open spec fn prefix<T>(before: Seq<T>, after: Seq<T>) -> bool {
    before.len() <= after.len() && after.take(before.len() as int) == before
}

pub proof fn lemma_prefix_reflexive<T>(s: Seq<T>)
    ensures prefix(s, s),
{ assert(s.take(s.len() as int) =~= s); }

pub proof fn lemma_prefix_push<T>(s: Seq<T>, value: T)
    ensures prefix(s, s.push(value)),
{ assert(s.push(value).take(s.len() as int) =~= s); }

pub proof fn lemma_prefix_from_take<T>(before: Seq<T>, after: Seq<T>)
    requires before.len() <= after.len(), after.take(before.len() as int) == before,
    ensures prefix(before, after),
{}

pub proof fn lemma_prefix_transitive<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires prefix(a, b), prefix(b, c),
    ensures prefix(a, c),
{
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

/// A next call appends only cached outcomes, never another path's referrals.
/// Split the range at the last child-call boundary rather than relying on
/// quantified prefix facts to discover that boundary during loop verification.
pub proof fn lemma_empty_closer_suffix(
    begin: nat, before: Seq<Delivery>, after: Seq<Delivery>,
)
    requires prefix(before, after),
        forall|d: int| #![auto] begin <= d < before.len() ==> before[d].closer.len() == 0,
        forall|d: int| #![auto] before.len() <= d < after.len() ==> after[d].closer.len() == 0,
    ensures forall|d: int| #![auto] begin <= d < after.len() ==> after[d].closer.len() == 0,
{
    assert forall|d: int| #![auto] begin <= d < after.len() implies after[d].closer.len() == 0 by {
        if d < before.len() {
            assert(after[d] == before[d]);
            assert(before[d].closer.len() == 0);
        } else {
            assert(before.len() <= d < after.len());
        }
    }
}

pub open spec fn certificates_extend(before: Seq<Lookup>, after: Seq<Lookup>) -> bool {
    &&& before.len() == after.len()
    &&& forall|i: int| #![auto] 0 <= i < before.len() ==>
        after[i].inv() && after[i].initial == before[i].initial
        && prefix(before[i].log@, after[i].log@)
}

pub proof fn lemma_certificates_reflexive(children: Seq<Lookup>)
    requires forall|i: int| #![auto] 0 <= i < children.len() ==> children[i].inv(),
    ensures certificates_extend(children, children),
{
    assert forall|i: int| #![auto] 0 <= i < children.len() implies
        children[i].inv() && children[i].initial == children[i].initial
            && prefix(children[i].log@, children[i].log@) by {
        lemma_prefix_reflexive(children[i].log@);
    }
}

pub proof fn lemma_certificate_frame(before: Seq<Lookup>, after: Seq<Lookup>, changed: int)
    requires before.len() == after.len(), 0 <= changed < before.len(),
        forall|i: int| #![auto] 0 <= i < before.len() ==> before[i].inv(),
        forall|i: int| 0 <= i < before.len() && i != changed ==> after[i] == before[i],
        after[changed].inv(), after[changed].initial == before[changed].initial,
        before[changed].log@.len() <= after[changed].log@.len(),
        after[changed].log@.take(before[changed].log@.len() as int) == before[changed].log@,
    ensures certificates_extend(before, after),
{
    lemma_prefix_from_take(before[changed].log@, after[changed].log@);
    assert forall|i: int| #![auto] 0 <= i < before.len() implies
        after[i].inv() && after[i].initial == before[i].initial
            && prefix(before[i].log@, after[i].log@) by {
        if i != changed { lemma_prefix_reflexive(before[i].log@); }
    }
}

pub proof fn lemma_certificates_transitive(a: Seq<Lookup>, b: Seq<Lookup>, c: Seq<Lookup>)
    requires certificates_extend(a, b), certificates_extend(b, c),
    ensures certificates_extend(a, c),
{
    assert forall|i: int| #![auto] 0 <= i < a.len() implies
        c[i].inv() && c[i].initial == a[i].initial && prefix(a[i].log@, c[i].log@) by {
        lemma_prefix_transitive(a[i].log@, b[i].log@, c[i].log@);
    }
}

/// The public executable result contract: sorted, deduplicated child union,
/// deliberately without a composite-level result-count truncation.
pub open spec fn merged_result_contract(children: Seq<Lookup>, out: Seq<Distance>) -> bool {
    &&& super::model::ordered(out)
    &&& forall|key: Distance| out.contains(key) <==> exists|i: int| #![auto]
        0 <= i < children.len()
        && result_keys(children[i].keys@, children[i].peers@, children[i].k as nat).contains(key)
}

pub struct Disjoint {
    pub children: Vec<Lookup>,
    pub contacted_peers: Vec<Contact>,
    pub next_path: usize,
    pub seeds: Ghost<Seq<Distance>>,
    pub schedule: Ghost<Seq<nat>>,
    pub deliveries: Ghost<Seq<Delivery>>,
}

impl Disjoint {
    pub open spec fn inv(self) -> bool {
        &&& self.children.len() > 0
        &&& self.next_path < self.children.len()
        &&& schedule_wf(self.schedule@, self.children.len() as nat)
        &&& self.next_path == schedule_cursor(self.schedule@, self.children.len() as nat)
        &&& forall|i: int| #![auto] 0 <= i < self.children.len() ==> self.children@[i].inv()
        &&& forall|i: int| #![auto] 0 <= i < self.contacted_peers.len() ==>
            self.contacted_peers@[i].initiated_by < self.children.len()
        &&& forall|i: int, j: int| #![auto] 0 <= i < j < self.contacted_peers.len() ==>
            self.contacted_peers@[i].key != self.contacted_peers@[j].key
        &&& forall|i: int| #![auto] 0 <= i < self.deliveries@.len() ==>
            self.deliveries@[i].path < self.children.len()
            && (self.deliveries@[i].closer.len() > 0 ==>
                self.deliveries@[i].success
                && authorized(self.contacted_peers@, self.deliveries@[i].path, self.deliveries@[i].peer))
        &&& forall|i: int, key: Distance| 0 <= i < self.children.len()
            && self.children@[i].keys@.contains(key) ==>
                knows(self.seeds@, self.deliveries@, i as nat, key)
    }

    pub fn with_config(keys: Vec<Distance>, k: usize, alpha: usize) -> (s: Self)
        requires k > 0, alpha > 0,
        ensures s.inv(), s.children.len() == alpha, s.contacted_peers.len() == 0,
            s.next_path == 0, s.schedule@.len() == 0, s.deliveries@.len() == 0,
            s.seeds@ == seed_keys(keys@),
            forall|i: int| #![auto] 0 <= i < s.children.len() ==>
                s.children@[i].keys@ == seed_keys(keys@),
    {
        // Upstream takes twenty inputs before cloning the seed vector.
        let mut seeds = Vec::new();
        let mut j = 0;
        while j < keys.len() && j < 20
            invariant 0 <= j <= keys.len(), j <= 20, seeds@ == keys@.take(j as int),
                k > 0, alpha > 0,
            decreases keys.len() - j,
        {
            seeds.push(keys[j]);
            j += 1;
            proof { assert(seeds@ =~= keys@.take(j as int)); }
        }
        let ghost seed_view = seed_keys(keys@);
        proof {
            assert(j == if keys.len() < 20 { keys.len() } else { 20 });
            assert(seeds@.take(if seeds.len() < 20 { seeds.len() as int } else { 20 }) =~= seeds@);
            assert(seeds@ =~= keys@.take(if keys.len() < 20 { keys.len() as int } else { 20 }));
            assert(seed_keys(seeds@) == seed_view);
        }
        let mut children: Vec<Lookup> = Vec::new();
        let mut i = 0;
        while i < alpha
            invariant 0 <= i <= alpha, children.len() == i,
                k > 0, alpha > 0,
                seed_keys(seeds@) == seed_view,
                forall|p: int| #![auto] 0 <= p < children.len() ==> children@[p].inv()
                    && children@[p].keys@ == seed_view,
            decreases alpha - i,
        {
            let mut copy = Vec::new();
            let mut n = 0;
            while n < seeds.len()
                invariant 0 <= n <= seeds.len(), copy@ == seeds@.take(n as int),
                    k > 0, alpha > 0,
                decreases seeds.len() - n,
            {
                copy.push(seeds[n]);
                n += 1;
                proof { assert(copy@ =~= seeds@.take(n as int)); }
            }
            proof { assert(copy@ =~= seeds@); }
            children.push(Lookup::with_config(copy, k, alpha));
            i += 1;
        }
        Disjoint { children, contacted_peers: Vec::new(), next_path: 0,
            seeds: Ghost(seed_view), schedule: Ghost(Seq::empty()), deliveries: Ghost(Seq::empty()) }
    }

    fn find(&self, peer: Distance) -> (found: Option<usize>)
        ensures match found {
            Some(i) => i < self.contacted_peers.len() && self.contacted_peers@[i as int].key == peer,
            None => !contacted(self.contacted_peers@, peer),
        },
    {
        let mut i = 0;
        while i < self.contacted_peers.len()
            invariant 0 <= i <= self.contacted_peers.len(),
                forall|j: int| #![auto] 0 <= j < i ==> self.contacted_peers@[j].key != peer,
            decreases self.contacted_peers.len() - i,
        {
            if self.contacted_peers[i].key.equal(&peer) { return Some(i); }
            i += 1;
        }
        None
    }

    fn set_response(&mut self, index: usize, response: Response)
        requires old(self).inv(), index < old(self).contacted_peers.len(),
        ensures self.inv(), self.children@ == old(self).children@,
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
            self.contacted_peers@ == old(self).contacted_peers@.update(index as int,
                Contact { response, ..old(self).contacted_peers@[index as int] }),
            forall|path: nat, peer: Distance|
                #[trigger] authorized(self.contacted_peers@, path, peer)
                    == authorized(old(self).contacted_peers@, path, peer),
    {
        let contact = self.contacted_peers[index];
        self.contacted_peers.set(index, Contact { response, ..contact });
        proof {
            assert forall|path: nat, peer: Distance|
                #[trigger] authorized(self.contacted_peers@, path, peer)
                    == authorized(old(self).contacted_peers@, path, peer) by {
                if authorized(old(self).contacted_peers@, path, peer) {
                    let c = choose|c: int| #![auto] 0 <= c < old(self).contacted_peers.len()
                        && old(self).contacted_peers@[c].key == peer
                        && old(self).contacted_peers@[c].initiated_by == path;
                    assert(self.contacted_peers@[c].key == peer && self.contacted_peers@[c].initiated_by == path);
                }
                if authorized(self.contacted_peers@, path, peer) {
                    let c = choose|c: int| #![auto] 0 <= c < self.contacted_peers.len()
                        && self.contacted_peers@[c].key == peer && self.contacted_peers@[c].initiated_by == path;
                    assert(old(self).contacted_peers@[c].key == peer && old(self).contacted_peers@[c].initiated_by == path);
                }
            }
        }
    }

    fn poll_child(&mut self, path: usize, now: u64, peer_timeout: u64) -> (poll: Poll)
        requires old(self).inv(), path < old(self).children.len(),
            now as int + peer_timeout as int <= u64::MAX,
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.contacted_peers@ == old(self).contacted_peers@,
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
            forall|i: int| 0 <= i < self.children.len() && i != path ==>
                self.children@[i] == old(self).children@[i],
            match poll {
                Poll::Contact(index) => index < self.children@[path as int].keys.len()
                    && count_uncontacted(self.children@[path as int].peers@) + 1
                        == count_uncontacted(old(self).children@[path as int].peers@),
                Poll::Finished => self.children@[path as int].finished,
                _ => !self.children@[path as int].finished,
            },
    {
        let poll = self.children[path].next(now, peer_timeout);
        proof { lemma_certificate_frame(old(self).children@, self.children@, path as int); }
        poll
    }

    // This is an executable call plus a proved knowledge/certificate bridge.
    // Its only child obligations are the actual Lookup callback postconditions.
    fn deliver_success(&mut self, path: usize, peer: Distance, closer: &Vec<Distance>) -> (updated: bool)
        requires old(self).inv(), path < old(self).children.len(),
            closer.len() > 0 ==> authorized(old(self).contacted_peers@, path as nat, peer),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.contacted_peers@ == old(self).contacted_peers@,
            self.next_path == old(self).next_path, self.schedule == old(self).schedule,
            self.seeds == old(self).seeds,
            self.deliveries@ == old(self).deliveries@.push(Delivery {
                path: path as nat, peer, closer: closer@, success: true, updated,
            }),
            prefix(old(self).deliveries@, self.deliveries@),
            forall|i: int| 0 <= i < self.children.len() && i != path ==> self.children@[i] == old(self).children@[i],
            self.children@[path as int].finished == old(self).children@[path as int].finished,
            closer.len() == 0 ==> self.children@[path as int].keys@ == old(self).children@[path as int].keys@
                && count_uncontacted(self.children@[path as int].peers@) == count_uncontacted(old(self).children@[path as int].peers@),
    {
        let updated = self.children[path].on_success(peer, closer);
        proof {
            lemma_certificate_frame(old(self).children@, self.children@, path as int);
            lemma_prefix_push(self.deliveries@, Delivery { path: path as nat, peer, closer: closer@, success: true, updated });
            self.deliveries = Ghost(self.deliveries@.push(Delivery {
                path: path as nat, peer, closer: closer@, success: true, updated,
            }));
            assert forall|i: int, key: Distance| 0 <= i < self.children.len()
                && self.children@[i].keys@.contains(key) implies knows(self.seeds@, self.deliveries@, i as nat, key) by {
                if old(self).children@[i].keys@.contains(key) {
                    if !self.seeds@.contains(key) {
                        let d = choose|d: int| #![auto] 0 <= d < old(self).deliveries@.len()
                            && old(self).deliveries@[d].path == i && old(self).deliveries@[d].success
                            && old(self).deliveries@[d].updated && old(self).deliveries@[d].closer.contains(key);
                        assert(self.deliveries@[d] == old(self).deliveries@[d]);
                    }
                } else { assert(self.deliveries@[old(self).deliveries@.len() as int].closer.contains(key)); }
            }
        }
        updated
    }

    fn deliver_failure(&mut self, path: usize, peer: Distance) -> (updated: bool)
        requires old(self).inv(), path < old(self).children.len(),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.contacted_peers@ == old(self).contacted_peers@,
            self.next_path == old(self).next_path, self.schedule == old(self).schedule,
            self.seeds == old(self).seeds,
            self.deliveries@ == old(self).deliveries@.push(Delivery {
                path: path as nat, peer, closer: Seq::empty(), success: false, updated,
            }),
            prefix(old(self).deliveries@, self.deliveries@),
            forall|i: int| 0 <= i < self.children.len() && i != path ==> self.children@[i] == old(self).children@[i],
            self.children@[path as int].finished == old(self).children@[path as int].finished,
            self.children@[path as int].keys@ == old(self).children@[path as int].keys@,
            count_uncontacted(self.children@[path as int].peers@) == count_uncontacted(old(self).children@[path as int].peers@),
    {
        let updated = self.children[path].on_failure(peer);
        proof {
            lemma_certificate_frame(old(self).children@, self.children@, path as int);
            lemma_prefix_push(self.deliveries@, Delivery { path: path as nat, peer, closer: Seq::empty(), success: false, updated });
            self.deliveries = Ghost(self.deliveries@.push(Delivery {
                path: path as nat, peer, closer: Seq::empty(), success: false, updated,
            }));
            assert forall|i: int, key: Distance| 0 <= i < self.children.len()
                && self.children@[i].keys@.contains(key) implies knows(self.seeds@, self.deliveries@, i as nat, key) by {
                if !self.seeds@.contains(key) {
                    let d = choose|d: int| #![auto] 0 <= d < old(self).deliveries@.len()
                        && old(self).deliveries@[d].path == i && old(self).deliveries@[d].success
                        && old(self).deliveries@[d].updated && old(self).deliveries@[d].closer.contains(key);
                    assert(self.deliveries@[d] == old(self).deliveries@[d]);
                }
            }
        }
        updated
    }

    pub fn on_success(&mut self, peer: Distance, closer: &Vec<Distance>) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path,
            self.contacted_peers.len() == old(self).contacted_peers.len(),
            forall|i: int| #![auto] 0 <= i < self.contacted_peers.len() ==>
                self.contacted_peers@[i].response == if updated && self.contacted_peers@[i].key == peer {
                    Response::Succeeded
                } else { old(self).contacted_peers@[i].response },
            updated == accepted_suffix(self.deliveries@, old(self).deliveries@.len()),
            contacted(old(self).contacted_peers@, peer) ==>
                authorized(self.contacted_peers@,
                    self.deliveries@[old(self).deliveries@.len() as int].path, peer),
            forall|i: int| #![auto] 0 <= i < self.contacted_peers.len() ==>
                self.contacted_peers@[i].key == old(self).contacted_peers@[i].key
                && self.contacted_peers@[i].initiated_by == old(self).contacted_peers@[i].initiated_by,
            !contacted(old(self).contacted_peers@, peer) ==> !updated && *self == *old(self),
            contacted(old(self).contacted_peers@, peer) ==>
                self.deliveries@.len() == old(self).deliveries@.len() + self.children.len()
                && (forall|p: int| 0 <= p < self.children.len() ==>
                    #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                        self.contacted_peers@, p, peer, true, closer@)),
            prefix(old(self).deliveries@, self.deliveries@),
    {
        proof { lemma_certificates_reflexive(self.children@); lemma_prefix_reflexive(self.deliveries@); }
        let index = match self.find(peer) { Some(i) => i, None => return false };
        let owner = self.contacted_peers[index].initiated_by;
        proof { assert(authorized(self.contacted_peers@, owner as nat, peer)); }
        let mut updated = self.deliver_success(owner, peer, closer);
        if updated {
            self.set_response(index, Response::Succeeded);
        }
        proof {
            lemma_accepted_push(old(self).deliveries@, old(self).deliveries@.len(),
                Delivery { path: owner as nat, peer, closer: closer@, success: true, updated });
            let d = old(self).deliveries@.len() as int;
            assert(d < self.deliveries@.len());
            assert(self.deliveries@[d] == (Delivery {
                path: owner as nat, peer, closer: closer@, success: true, updated,
            }));
            assert(authorized(self.contacted_peers@, owner as nat, peer));
            assert(delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                self.contacted_peers@, owner as int, peer, true, closer@));
        }
        let empty = Vec::new();
        let mut i = 0;
        while i < self.children.len()
            invariant self.inv(), 0 <= i <= self.children.len(), owner < self.children.len(),
                self.seeds == old(self).seeds, self.schedule == old(self).schedule,
                self.next_path == old(self).next_path,
                certificates_extend(old(self).children@, self.children@),
                prefix(old(self).deliveries@, self.deliveries@), empty.len() == 0,
                self.contacted_peers.len() == old(self).contacted_peers.len(),
                forall|j: int| #![auto] 0 <= j < self.contacted_peers.len() ==>
                    self.contacted_peers@[j].response == if updated && self.contacted_peers@[j].key == peer {
                        Response::Succeeded
                    } else { old(self).contacted_peers@[j].response },
                updated == accepted_suffix(self.deliveries@, old(self).deliveries@.len()),
                index < self.contacted_peers.len(), self.contacted_peers@[index as int].key == peer,
                self.deliveries@[old(self).deliveries@.len() as int].path == owner,
                forall|j: int| #![auto] 0 <= j < self.contacted_peers.len() ==>
                    self.contacted_peers@[j].key == old(self).contacted_peers@[j].key
                    && self.contacted_peers@[j].initiated_by == old(self).contacted_peers@[j].initiated_by,
                authorized(self.contacted_peers@, owner as nat, peer),
                self.deliveries@.len() == old(self).deliveries@.len() + 1 + i - if owner < i { 1int } else { 0int },
                forall|p: int| 0 <= p < self.children.len() && (p < i || p == owner) ==>
                    #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                        self.contacted_peers@, p, peer, true, closer@),
            decreases self.children.len() - i,
        {
            if i != owner {
                let ghost before = self.children@;
                let ghost deliveries = self.deliveries@;
                let ghost contacts = self.contacted_peers@;
                let accepted = self.deliver_success(i, peer, &empty);
                proof {
                    lemma_accepted_push(deliveries, old(self).deliveries@.len(),
                        Delivery { path: i as nat, peer, closer: empty@, success: true, updated: accepted });
                }
                if accepted && !updated {
                    self.set_response(index, Response::Succeeded);
                    updated = true;
                }
                proof {
                    lemma_certificates_transitive(old(self).children@, before, self.children@);
                    lemma_prefix_transitive(old(self).deliveries@, deliveries, self.deliveries@);
                    assert(self.deliveries@[deliveries.len() as int].path == i);
                    assert forall|p: int| 0 <= p < self.children.len() && (p <= i || p == owner) implies
                        #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                            self.contacted_peers@, p, peer, true, closer@) by {
                        if p == i {
                            assert(!authorized(self.contacted_peers@, p as nat, peer));
                            assert(self.deliveries@[deliveries.len() as int].closer == Seq::<Distance>::empty());
                        } else {
                            assert(delivery_at_path(deliveries, old(self).deliveries@.len(),
                                contacts, p, peer, true, closer@));
                            lemma_delivery_prefix(deliveries, self.deliveries@, old(self).deliveries@.len(),
                                contacts, p, peer, true, closer@);
                            assert(authorized(contacts, p as nat, peer)
                                == authorized(self.contacted_peers@, p as nat, peer));
                        }
                    }
                }
            }
            i += 1;
        }
        updated
    }

    pub fn on_failure(&mut self, peer: Distance) -> (updated: bool)
        requires old(self).inv(),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path,
            self.contacted_peers.len() == old(self).contacted_peers.len(),
            forall|i: int| #![auto] 0 <= i < self.contacted_peers.len() ==>
                self.contacted_peers@[i].response == if updated && self.contacted_peers@[i].key == peer {
                    Response::Failed
                } else { old(self).contacted_peers@[i].response },
            updated == accepted_suffix(self.deliveries@, old(self).deliveries@.len()),
            contacted(old(self).contacted_peers@, peer) ==>
                authorized(self.contacted_peers@,
                    self.deliveries@[old(self).deliveries@.len() as int].path, peer),
            forall|i: int| #![auto] 0 <= i < self.contacted_peers.len() ==>
                self.contacted_peers@[i].key == old(self).contacted_peers@[i].key
                && self.contacted_peers@[i].initiated_by == old(self).contacted_peers@[i].initiated_by,
            !contacted(old(self).contacted_peers@, peer) ==> !updated && *self == *old(self),
            contacted(old(self).contacted_peers@, peer) ==>
                self.deliveries@.len() == old(self).deliveries@.len() + self.children.len()
                && (forall|p: int| 0 <= p < self.children.len() ==>
                    #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                        self.contacted_peers@, p, peer, false, Seq::empty())),
            prefix(old(self).deliveries@, self.deliveries@),
    {
        proof { lemma_certificates_reflexive(self.children@); lemma_prefix_reflexive(self.deliveries@); }
        let index = match self.find(peer) { Some(i) => i, None => return false };
        let owner = self.contacted_peers[index].initiated_by;
        proof { assert(authorized(self.contacted_peers@, owner as nat, peer)); }
        let mut updated = self.deliver_failure(owner, peer);
        if updated {
            self.set_response(index, Response::Failed);
        }
        proof {
            lemma_accepted_push(old(self).deliveries@, old(self).deliveries@.len(),
                Delivery { path: owner as nat, peer, closer: Seq::empty(), success: false, updated });
            let d = old(self).deliveries@.len() as int;
            assert(d < self.deliveries@.len());
            assert(self.deliveries@[d] == (Delivery {
                path: owner as nat, peer, closer: Seq::empty(), success: false, updated,
            }));
            assert(delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                self.contacted_peers@, owner as int, peer, false, Seq::empty()));
        }
        let mut i = 0;
        while i < self.children.len()
            invariant self.inv(), 0 <= i <= self.children.len(), owner < self.children.len(),
                self.seeds == old(self).seeds, self.schedule == old(self).schedule,
                self.next_path == old(self).next_path,
                certificates_extend(old(self).children@, self.children@),
                prefix(old(self).deliveries@, self.deliveries@),
                self.contacted_peers.len() == old(self).contacted_peers.len(),
                forall|j: int| #![auto] 0 <= j < self.contacted_peers.len() ==>
                    self.contacted_peers@[j].response == if updated && self.contacted_peers@[j].key == peer {
                        Response::Failed
                    } else { old(self).contacted_peers@[j].response },
                updated == accepted_suffix(self.deliveries@, old(self).deliveries@.len()),
                index < self.contacted_peers.len(), self.contacted_peers@[index as int].key == peer,
                self.deliveries@[old(self).deliveries@.len() as int].path == owner,
                authorized(self.contacted_peers@, owner as nat, peer),
                forall|j: int| #![auto] 0 <= j < self.contacted_peers.len() ==>
                    self.contacted_peers@[j].key == old(self).contacted_peers@[j].key
                    && self.contacted_peers@[j].initiated_by == old(self).contacted_peers@[j].initiated_by,
                self.deliveries@.len() == old(self).deliveries@.len() + 1 + i - if owner < i { 1int } else { 0int },
                forall|p: int| 0 <= p < self.children.len() && (p < i || p == owner) ==>
                    #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                        self.contacted_peers@, p, peer, false, Seq::empty()),
            decreases self.children.len() - i,
        {
            if i != owner {
                let ghost before = self.children@;
                let ghost deliveries = self.deliveries@;
                let ghost contacts = self.contacted_peers@;
                let accepted = self.deliver_failure(i, peer);
                proof {
                    lemma_accepted_push(deliveries, old(self).deliveries@.len(),
                        Delivery { path: i as nat, peer, closer: Seq::empty(), success: false, updated: accepted });
                }
                if accepted && !updated {
                    self.set_response(index, Response::Failed);
                    updated = true;
                }
                proof {
                    lemma_certificates_transitive(old(self).children@, before, self.children@);
                    lemma_prefix_transitive(old(self).deliveries@, deliveries, self.deliveries@);
                    assert(self.deliveries@[deliveries.len() as int].path == i);
                    assert forall|p: int| 0 <= p < self.children.len() && (p <= i || p == owner) implies
                        #[trigger] delivery_at_path(self.deliveries@, old(self).deliveries@.len(),
                            self.contacted_peers@, p, peer, false, Seq::empty()) by {
                        if p == i {
                            assert(self.deliveries@[deliveries.len() as int].closer == Seq::<Distance>::empty());
                        } else {
                            assert(delivery_at_path(deliveries, old(self).deliveries@.len(),
                                contacts, p, peer, false, Seq::empty()));
                            lemma_delivery_prefix(deliveries, self.deliveries@, old(self).deliveries@.len(),
                                contacts, p, peer, false, Seq::empty());
                            assert(authorized(contacts, p as nat, peer)
                                == authorized(self.contacted_peers@, p as nat, peer));
                        }
                    }
                }
            }
            i += 1;
        }
        updated
    }

    /// Poll one scheduled child until it either stops or yields a globally new
    /// contact. Cached outcomes are delivered before polling this child again.
    fn next_on_path(&mut self, path: usize, now: u64, peer_timeout: u64) -> (poll: DisjointPoll)
        requires old(self).inv(), path < old(self).children.len(),
            now as int + peer_timeout as int <= u64::MAX,
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path,
            forall|i: int| 0 <= i < self.children.len() && i != path ==>
                self.children@[i] == old(self).children@[i],
            prefix(old(self).deliveries@, self.deliveries@),
            forall|d: int| #![auto] old(self).deliveries@.len() <= d < self.deliveries@.len() ==>
                self.deliveries@[d].closer.len() == 0,
            match poll {
                DisjointPoll::Contact(peer) => !contacted(old(self).contacted_peers@, peer)
                    && self.contacted_peers@ == old(self).contacted_peers@.push(Contact {
                        key: peer, initiated_by: path, response: Response::Waiting,
                    }),
                _ => self.contacted_peers@ == old(self).contacted_peers@,
            },
            matches!(poll, DisjointPoll::Finished) ==> self.children@[path as int].finished,
    {
        proof {
            lemma_certificates_reflexive(self.children@);
            lemma_prefix_reflexive(self.deliveries@);
        }
        loop
            invariant self.inv(), path < self.children.len(),
                now as int + peer_timeout as int <= u64::MAX,
                self.seeds == old(self).seeds, self.schedule == old(self).schedule,
                self.next_path == old(self).next_path,
                self.contacted_peers@ == old(self).contacted_peers@,
                certificates_extend(old(self).children@, self.children@),
                forall|i: int| 0 <= i < self.children.len() && i != path ==>
                    self.children@[i] == old(self).children@[i],
                prefix(old(self).deliveries@, self.deliveries@),
                forall|d: int| #![auto] old(self).deliveries@.len() <= d < self.deliveries@.len() ==>
                    self.deliveries@[d].closer.len() == 0,
            decreases count_uncontacted(self.children@[path as int].peers@),
        {
            let ghost before = self.children@;
            let poll = self.poll_child(path, now, peer_timeout);
            proof { lemma_certificates_transitive(old(self).children@, before, self.children@); }
            match poll {
                Poll::Waiting => return DisjointPoll::Waiting,
                Poll::AtCapacity => return DisjointPoll::AtCapacity,
                Poll::Finished => return DisjointPoll::Finished,
                Poll::Contact(index) => {
                    let peer = self.children[path].keys[index];
                    match self.find(peer) {
                        Some(contact_index) => {
                            let ghost before_delivery = self.children@;
                            let ghost deliveries = self.deliveries@;
                            match self.contacted_peers[contact_index].response {
                                Response::Waiting => { proof {
                                    lemma_certificates_reflexive(self.children@);
                                    lemma_prefix_reflexive(self.deliveries@);
                                } },
                                Response::Succeeded => {
                                    let empty = Vec::new();
                                    self.deliver_success(path, peer, &empty);
                                },
                                Response::Failed => { self.deliver_failure(path, peer); },
                            }
                            proof {
                                lemma_certificates_transitive(old(self).children@, before_delivery, self.children@);
                                lemma_prefix_transitive(old(self).deliveries@, deliveries, self.deliveries@);
                            }
                        },
                        None => {
                            self.contacted_peers.push(Contact { key: peer, initiated_by: path, response: Response::Waiting });
                            proof {
                                assert forall|d: int| #![auto] 0 <= d < self.deliveries@.len()
                                    && self.deliveries@[d].closer.len() > 0 implies
                                    authorized(self.contacted_peers@, self.deliveries@[d].path, self.deliveries@[d].peer) by {
                                    let c = choose|c: int| #![auto] 0 <= c < old(self).contacted_peers.len()
                                        && old(self).contacted_peers@[c].key == self.deliveries@[d].peer
                                        && old(self).contacted_peers@[c].initiated_by == self.deliveries@[d].path;
                                    assert(self.contacted_peers@[c] == old(self).contacted_peers@[c]);
                                }
                            }
                            return DisjointPoll::Contact(peer);
                        },
                    }
                },
            }
        }
    }

    pub fn next(&mut self, now: u64, peer_timeout: u64) -> (poll: DisjointPoll)
        requires old(self).inv(), now as int + peer_timeout as int <= u64::MAX,
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.seeds == old(self).seeds,
            prefix(old(self).schedule@, self.schedule@),
            old(self).schedule@.len() < self.schedule@.len()
                <= old(self).schedule@.len() + self.children.len(),
            forall|i: int, j: int| old(self).schedule@.len() <= i < j < self.schedule@.len() ==>
                self.schedule@[i] != self.schedule@[j],
            prefix(old(self).deliveries@, self.deliveries@),
            forall|i: int| #![auto] old(self).deliveries@.len() <= i < self.deliveries@.len() ==>
                self.deliveries@[i].closer.len() == 0,
            match poll {
                DisjointPoll::Contact(peer) => !contacted(old(self).contacted_peers@, peer)
                    && self.contacted_peers@ == old(self).contacted_peers@.push(Contact {
                        key: peer, initiated_by: self.schedule@.last() as usize, response: Response::Waiting,
                    }),
                _ => self.contacted_peers@ == old(self).contacted_peers@,
            },
            matches!(poll, DisjointPoll::Finished) ==>
                forall|i: int| #![auto] 0 <= i < self.children.len() ==> self.children@[i].finished,
    {
        let mut state = DisjointPoll::Finished;
        let mut visited = 0;
        proof {
            lemma_certificates_reflexive(self.children@);
            lemma_prefix_reflexive(self.schedule@);
            lemma_prefix_reflexive(self.deliveries@);
        }
        while visited < self.children.len()
            invariant self.inv(), 0 <= visited <= self.children.len(),
                self.seeds == old(self).seeds, self.contacted_peers@ == old(self).contacted_peers@,
                certificates_extend(old(self).children@, self.children@),
                prefix(old(self).schedule@, self.schedule@),
                self.schedule@.len() == old(self).schedule@.len() + visited,
                prefix(old(self).deliveries@, self.deliveries@),
                forall|d: int| #![auto] old(self).deliveries@.len() <= d < self.deliveries@.len() ==>
                    self.deliveries@[d].closer.len() == 0,
                !matches!(state, DisjointPoll::Contact(_)),
                matches!(state, DisjointPoll::Finished) ==> forall|d: int| #![auto]
                    old(self).schedule@.len() <= d < self.schedule@.len() ==>
                        self.children@[self.schedule@[d] as int].finished,
                now as int + peer_timeout as int <= u64::MAX,
            decreases self.children.len() - visited,
        {
            let ghost before_children = self.children@;
            let ghost before_deliveries = self.deliveries@;
            let ghost before_schedule = self.schedule@;
            let path = self.next_path;
            if self.next_path + 1 == self.children.len() { self.next_path = 0; }
            else { self.next_path += 1; }
            proof {
                self.schedule = Ghost(before_schedule.push(path as nat));
                lemma_prefix_push(before_schedule, path as nat);
                lemma_prefix_transitive(old(self).schedule@, before_schedule, self.schedule@);
                assert forall|i: int| #![auto] 0 <= i < self.schedule@.len() implies
                    self.schedule@[i] < self.children.len()
                    && self.schedule@[i] == schedule_cursor(self.schedule@.take(i), self.children.len() as nat) by {
                    if i < before_schedule.len() { assert(self.schedule@.take(i) =~= before_schedule.take(i)); }
                    else { assert(self.schedule@.take(i) =~= before_schedule); }
                }
                theorem_round_robin(self.schedule@, self.children.len() as nat,
                    old(self).schedule@.len() as int,
                    (self.schedule@.len() - old(self).schedule@.len()) as nat);
            }
            visited += 1;
            let poll = self.next_on_path(path, now, peer_timeout);
            proof {
                lemma_certificates_transitive(old(self).children@, before_children, self.children@);
                lemma_prefix_transitive(old(self).deliveries@, before_deliveries, self.deliveries@);
                lemma_empty_closer_suffix(old(self).deliveries@.len(), before_deliveries, self.deliveries@);
            }
            match poll {
                DisjointPoll::Contact(peer) => return DisjointPoll::Contact(peer),
                DisjointPoll::Waiting => { state = DisjointPoll::Waiting; },
                DisjointPoll::AtCapacity => {
                    if matches!(state, DisjointPoll::Finished) { state = DisjointPoll::AtCapacity; }
                },
                DisjointPoll::Finished => {
                    proof {
                        if matches!(state, DisjointPoll::Finished) {
                            assert forall|d: int| #![auto] old(self).schedule@.len() <= d < self.schedule@.len()
                                implies self.children@[self.schedule@[d] as int].finished by {
                                if d == self.schedule@.len() - 1 {
                                    assert(self.schedule@[d] == path);
                                } else {
                                    assert(self.schedule@[d] != path);
                                    assert(before_children[before_schedule[d] as int].finished);
                                }
                            }
                        }
                    }
                },
            }
        }
        proof {
            theorem_round_robin(self.schedule@, self.children.len() as nat,
                old(self).schedule@.len() as int,
                (self.schedule@.len() - old(self).schedule@.len()) as nat);
            if matches!(state, DisjointPoll::Finished) {
                assert forall|i: int| #![auto] 0 <= i < self.children.len() implies self.children@[i].finished by {
                    lemma_cycle_covers(self.schedule@, self.children.len() as nat,
                        old(self).schedule@.len() as int, i as nat);
                    let d = choose|d: int| old(self).schedule@.len() <= d < self.schedule@.len()
                        && self.schedule@[d] == i;
                    assert(self.children@[self.schedule@[d] as int].finished);
                }
            }
        }
        state
    }

    pub fn is_finished(&self) -> (finished: bool)
        ensures finished == (forall|i: int| #![auto] 0 <= i < self.children.len() ==> self.children@[i].finished),
    {
        let mut i = 0;
        while i < self.children.len()
            invariant 0 <= i <= self.children.len(),
                forall|j: int| #![auto] 0 <= j < i ==> self.children@[j].finished,
            decreases self.children.len() - i,
        {
            if !self.children[i].finished { return false; }
            i += 1;
        }
        true
    }

    pub fn finish_paths(&mut self, peers: &Vec<Distance>) -> (finished: bool)
        requires old(self).inv(),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.contacted_peers@ == old(self).contacted_peers@,
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
            forall|i: int| #![auto] 0 <= i < self.children.len() ==>
                self.children@[i].finished == (old(self).children@[i].finished
                    || exists|j: int| 0 <= j < peers.len() && authorized(self.contacted_peers@, i as nat, peers@[j])),
            finished == (forall|i: int| #![auto] 0 <= i < self.children.len() ==> self.children@[i].finished),
    {
        let mut i = 0;
        proof { lemma_certificates_reflexive(self.children@); }
        while i < peers.len()
            invariant self.inv(), 0 <= i <= peers.len(),
                self.contacted_peers@ == old(self).contacted_peers@,
                self.seeds == old(self).seeds, self.schedule == old(self).schedule,
                self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
                certificates_extend(old(self).children@, self.children@),
                forall|p: int| #![auto] 0 <= p < self.children.len() ==>
                    self.children@[p].finished == (old(self).children@[p].finished
                        || exists|j: int| 0 <= j < i && authorized(self.contacted_peers@, p as nat, peers@[j])),
            decreases peers.len() - i,
        {
            if let Some(index) = self.find(peers[i]) {
                let owner = self.contacted_peers[index].initiated_by;
                let ghost before = self.children@;
                self.children[owner].finish();
                proof {
                    lemma_certificate_frame(before, self.children@, owner as int);
                    lemma_certificates_transitive(old(self).children@, before, self.children@);
                }
            }
            i += 1;
        }
        self.is_finished()
    }

    pub fn finish(&mut self)
        requires old(self).inv(),
        ensures self.inv(), certificates_extend(old(self).children@, self.children@),
            self.contacted_peers@ == old(self).contacted_peers@,
            self.seeds == old(self).seeds, self.schedule == old(self).schedule,
            self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
            forall|i: int| #![auto] 0 <= i < self.children.len() ==> self.children@[i].finished,
    {
        let mut i = 0;
        proof { lemma_certificates_reflexive(self.children@); }
        while i < self.children.len()
            invariant self.inv(), 0 <= i <= self.children.len(),
                self.contacted_peers@ == old(self).contacted_peers@,
                self.seeds == old(self).seeds, self.schedule == old(self).schedule,
                self.next_path == old(self).next_path, self.deliveries == old(self).deliveries,
                certificates_extend(old(self).children@, self.children@),
                forall|j: int| #![auto] 0 <= j < i ==> self.children@[j].finished,
            decreases self.children.len() - i,
        {
            let ghost before = self.children@;
            self.children[i].finish();
            proof {
                lemma_certificate_frame(before, self.children@, i as int);
                lemma_certificates_transitive(old(self).children@, before, self.children@);
            }
            i += 1;
        }
    }

    pub fn results(&self) -> (out: Vec<Distance>)
        requires self.inv(),
        ensures super::model::ordered(out@),
            forall|key: Distance| out@.contains(key) <==> exists|i: int| #![auto]
                0 <= i < self.children.len()
                && result_keys(self.children@[i].keys@, self.children@[i].peers@,
                    self.children@[i].k as nat).contains(key),
            merged_result_contract(self.children@, out@),
    {
        let mut paths: Vec<Vec<Distance>> = Vec::new();
        let mut i = 0;
        while i < self.children.len()
            invariant self.inv(), 0 <= i <= self.children.len(), paths.len() == i,
                forall|j: int| #![auto] 0 <= j < paths.len() ==>
                    super::model::ordered(paths@[j]@)
                    && paths@[j]@ == result_keys(self.children@[j].keys@,
                        self.children@[j].peers@, self.children@[j].k as nat),
            decreases self.children.len() - i,
        {
            paths.push(self.children[i].results());
            i += 1;
        }
        let ghost path_views = paths@;
        let out = merge_results(paths);
        proof {
            assert forall|key: Distance| out@.contains(key) <==> (exists|p: int| #![auto]
                0 <= p < self.children.len() && result_keys(self.children@[p].keys@,
                    self.children@[p].peers@, self.children@[p].k as nat).contains(key)) by {
                if out@.contains(key) {
                    let p = choose|p: int| #![auto] 0 <= p < path_views.len() && path_views[p]@.contains(key);
                    assert(result_keys(self.children@[p].keys@, self.children@[p].peers@,
                        self.children@[p].k as nat).contains(key));
                }
                if exists|p: int| #![auto] 0 <= p < self.children.len()
                    && result_keys(self.children@[p].keys@, self.children@[p].peers@, self.children@[p].k as nat).contains(key) {
                    let p = choose|p: int| #![auto] 0 <= p < self.children.len()
                        && result_keys(self.children@[p].keys@, self.children@[p].peers@, self.children@[p].k as nat).contains(key);
                    assert(path_views[p]@.contains(key));
                    assert(all_results(path_views, key));
                }
            }
        }
        out
    }
}

/// Compose a child's proved global-nearest equality with the actual
/// Disjoint::results contract. Other paths may add results: this establishes
/// coverage, never equality to a globally truncated k-element answer.
pub proof fn theorem_global_prefix_in_union(
    s: Disjoint, out: Seq<Distance>, path: int, world: Seq<Distance>,
)
    requires s.inv(), 0 <= path < s.children.len(), super::model::ordered(world),
        merged_result_contract(s.children@, out),
        result_keys(s.children@[path].keys@, s.children@[path].peers@, s.children@[path].k as nat)
            == world.take(super::composition_lookup::prefix_length(world, s.children@[path].k as nat)),
    ensures super::composition_lookup::subset(
        world.take(super::composition_lookup::prefix_length(world, s.children@[path].k as nat)), out),
{
    let closest = world.take(super::composition_lookup::prefix_length(world, s.children@[path].k as nat));
    assert forall|i: int| 0 <= i < closest.len() implies out.contains(#[trigger] closest[i]) by {
        assert(closest.contains(closest[i]));
        assert(result_keys(s.children@[path].keys@, s.children@[path].peers@,
            s.children@[path].k as nat).contains(closest[i]));
        assert(exists|p: int| #![auto] 0 <= p < s.children.len()
            && result_keys(s.children@[p].keys@, s.children@[p].peers@,
                s.children@[p].k as nat).contains(closest[i]));
    }
}

/// Non-seed knowledge is justified by an executed, accepted success delivery
/// to the path that initiated the corresponding network contact.
pub proof fn theorem_knowledge_ownership(s: Disjoint, path: int, key: Distance)
    requires s.inv(), 0 <= path < s.children.len(),
        s.children@[path].keys@.contains(key), !s.seeds@.contains(key),
    ensures exists|d: int| #![auto] 0 <= d < s.deliveries@.len()
        && s.deliveries@[d].path == path && s.deliveries@[d].success
        && s.deliveries@[d].updated && s.deliveries@[d].closer.contains(key)
        && authorized(s.contacted_peers@, path as nat, s.deliveries@[d].peer),
{
    let d = choose|d: int| #![auto] 0 <= d < s.deliveries@.len()
        && s.deliveries@[d].path == path && s.deliveries@[d].success
        && s.deliveries@[d].updated && s.deliveries@[d].closer.contains(key);
    assert(s.deliveries@[d].closer.len() > 0);
}

pub open spec fn cursors_wf(paths: Seq<Vec<Distance>>, cursors: Seq<usize>) -> bool {
    paths.len() == cursors.len()
        && forall|i: int| #![auto] 0 <= i < paths.len() ==>
            cursors[i] <= paths[i].len() && super::model::ordered(paths[i]@)
}

pub open spec fn remaining(paths: Seq<Vec<Distance>>, cursors: Seq<usize>, key: Distance) -> bool {
    exists|i: int, j: int| 0 <= i < paths.len()
        && cursors[i] <= j < paths[i].len() && paths[i]@[j] == key
}

pub open spec fn all_results(paths: Seq<Vec<Distance>>, key: Distance) -> bool {
    exists|i: int| #![auto] 0 <= i < paths.len() && paths[i]@.contains(key)
}

pub open spec fn remaining_count(paths: Seq<Vec<Distance>>, cursors: Seq<usize>) -> nat
    decreases paths.len(),
{
    if paths.len() == 0 { 0 } else {
        remaining_count(paths.drop_last(), cursors.drop_last())
            + (paths.last().len() - cursors.last()) as nat
    }
}

pub proof fn lemma_advance_cursor(paths: Seq<Vec<Distance>>, cursors: Seq<usize>, index: int)
    requires cursors_wf(paths, cursors), 0 <= index < paths.len(),
        cursors[index] < paths[index].len(),
    ensures
        cursors_wf(paths, cursors.update(index, (cursors[index] + 1) as usize)),
        remaining_count(paths, cursors.update(index, (cursors[index] + 1) as usize)) + 1
            == remaining_count(paths, cursors),
    decreases paths.len(),
{
    let updated = cursors.update(index, (cursors[index] + 1) as usize);
    if index == paths.len() - 1 { assert(updated.drop_last() =~= cursors.drop_last()); }
    else {
        assert(updated.drop_last() =~= cursors.drop_last().update(index, (cursors[index] + 1) as usize));
        lemma_advance_cursor(paths.drop_last(), cursors.drop_last(), index);
    }
}

pub proof fn lemma_drop_duplicate(paths: Seq<Vec<Distance>>, cursors: Seq<usize>, keep: int, drop: int)
    requires cursors_wf(paths, cursors), 0 <= keep < paths.len(), 0 <= drop < paths.len(),
        keep != drop, cursors[keep] < paths[keep].len(), cursors[drop] < paths[drop].len(),
        paths[keep]@[cursors[keep] as int] == paths[drop]@[cursors[drop] as int],
    ensures forall|key: Distance|
        remaining(paths, cursors.update(drop, (cursors[drop] + 1) as usize), key)
            == remaining(paths, cursors, key),
{
    let updated = cursors.update(drop, (cursors[drop] + 1) as usize);
    assert forall|key: Distance| remaining(paths, cursors, key) implies remaining(paths, updated, key) by {
        let (i, j) = choose|i: int, j: int| 0 <= i < paths.len()
            && cursors[i] <= j < paths[i].len() && paths[i]@[j] == key;
        if i == drop && j == cursors[drop] {
            assert(paths[keep]@[cursors[keep] as int] == key);
            assert(updated[keep] == cursors[keep]);
        } else { assert(updated[i] <= j); }
    }
    assert forall|key: Distance| remaining(paths, updated, key) implies remaining(paths, cursors, key) by {
        let (i, j) = choose|i: int, j: int| 0 <= i < paths.len()
            && updated[i] <= j < paths[i].len() && paths[i]@[j] == key;
        assert(cursors[i] <= j);
    }
}

pub open spec fn selected(paths: Seq<Vec<Distance>>, cursors: Seq<usize>, end: nat, best: Option<usize>) -> bool {
    match best {
        None => forall|i: int| #![auto] 0 <= i < end ==> cursors[i] == paths[i].len(),
        Some(a) => a < end && if cursors[a as int] == paths[a as int].len() {
            forall|i: int| #![auto] 0 <= i < end ==> cursors[i] == paths[i].len()
        } else {
            forall|i: int| #![auto] 0 <= i < end && i != a && cursors[i] < paths[i].len() ==>
                distance_lt(paths[a as int]@[cursors[a as int] as int], paths[i]@[cursors[i] as int])
        },
    }
}

pub proof fn lemma_pop_minimum(paths: Seq<Vec<Distance>>, cursors: Seq<usize>, index: usize)
    requires cursors_wf(paths, cursors), index < paths.len(),
        cursors[index as int] < paths[index as int].len(),
        selected(paths, cursors, paths.len(), Some(index)),
    ensures
        forall|key: Distance| remaining(paths, cursors, key) <==>
            key == paths[index as int]@[cursors[index as int] as int]
                || remaining(paths, cursors.update(index as int, (cursors[index as int] + 1) as usize), key),
        forall|key: Distance| remaining(paths, cursors.update(index as int, (cursors[index as int] + 1) as usize), key) ==>
            distance_lt(paths[index as int]@[cursors[index as int] as int], key),
{
    let updated = cursors.update(index as int, (cursors[index as int] + 1) as usize);
    let minimum = paths[index as int]@[cursors[index as int] as int];
    assert forall|key: Distance| remaining(paths, cursors, key) implies
        key == minimum || remaining(paths, updated, key) by {
        let (i, j) = choose|i: int, j: int| 0 <= i < paths.len()
            && cursors[i] <= j < paths[i].len() && paths[i]@[j] == key;
        if i != index || j > cursors[index as int] { assert(updated[i] <= j); }
    }
    assert forall|key: Distance| #![auto] remaining(paths, updated, key) implies
        distance_lt(minimum, key) && remaining(paths, cursors, key) by {
        let (i, j) = choose|i: int, j: int| 0 <= i < paths.len()
            && updated[i] <= j < paths[i].len() && paths[i]@[j] == key;
        assert(cursors[i] <= j);
        if i == index { assert(cursors[i] < j); }
        else if cursors[i] < j {
            lemma_distance_order(minimum, paths[i]@[cursors[i] as int], key);
        }
    }
    assert(remaining(paths, cursors, minimum));
}

/// This is the upstream ResultIter fold, including eager removal of a duplicate
/// from the later path even if a still-later path supplies the minimum.
pub fn merge_results(paths: Vec<Vec<Distance>>) -> (out: Vec<Distance>)
    requires forall|i: int| #![auto] 0 <= i < paths.len() ==> super::model::ordered(paths@[i]@),
    ensures super::model::ordered(out@),
        forall|key: Distance| out@.contains(key) == all_results(paths@, key),
{
    let mut cursors = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant 0 <= i <= paths.len(), cursors.len() == i,
            forall|j: int| 0 <= j < i ==> cursors@[j] == 0,
        decreases paths.len() - i,
    { cursors.push(0usize); i += 1; }
    let mut out: Vec<Distance> = Vec::new();
    proof {
        assert forall|key: Distance| #![auto] all_results(paths@, key) == remaining(paths@, cursors@, key) by {
            if all_results(paths@, key) {
                let p = choose|p: int| #![auto] 0 <= p < paths.len() && paths@[p]@.contains(key);
                let j = choose|j: int| 0 <= j < paths@[p].len() && paths@[p]@[j] == key;
                assert(cursors@[p] <= j);
            }
        }
    }
    loop
        invariant cursors_wf(paths@, cursors@), super::model::ordered(out@),
            forall|key: Distance| #![auto] all_results(paths@, key) == (out@.contains(key) || remaining(paths@, cursors@, key)),
            forall|o: int, key: Distance| 0 <= o < out.len() && remaining(paths@, cursors@, key) ==>
                distance_lt(out@[o], key),
        decreases remaining_count(paths@, cursors@),
    {
        let ghost entry_count = remaining_count(paths@, cursors@);
        let mut best: Option<usize> = None;
        let mut j = 0;
        while j < paths.len()
            invariant 0 <= j <= paths.len(), cursors_wf(paths@, cursors@),
                selected(paths@, cursors@, j as nat, best),
                remaining_count(paths@, cursors@) <= entry_count,
                super::model::ordered(out@),
                forall|key: Distance| #![auto] all_results(paths@, key) == (out@.contains(key) || remaining(paths@, cursors@, key)),
                forall|o: int, key: Distance| 0 <= o < out.len() && remaining(paths@, cursors@, key) ==>
                    distance_lt(out@[o], key),
            decreases paths.len() - j,
        {
            match best {
                None => { best = Some(j); },
                Some(a) => {
                    if cursors[a] < paths[a].len() {
                        if cursors[j] < paths[j].len() {
                            let next_a = paths[a][cursors[a]];
                            let next_b = paths[j][cursors[j]];
                            if next_a.equal(&next_b) {
                                let ghost before = cursors@;
                                proof {
                                    lemma_drop_duplicate(paths@, before, a as int, j as int);
                                    lemma_advance_cursor(paths@, before, j as int);
                                }
                                let next = cursors[j] + 1;
                                cursors.set(j, next);
                                proof {
                                    if next < paths@[j as int].len() {
                                        assert(distance_lt(next_a, paths@[j as int]@[next as int]));
                                    }
                                }
                            } else if !next_a.less(&next_b) {
                                proof {
                                    lemma_distance_order(next_a, next_b, next_a);
                                    assert forall|p: int| #![auto] 0 <= p < j && cursors@[p] < paths@[p].len() implies
                                        distance_lt(next_b, paths@[p]@[cursors@[p] as int]) by {
                                        lemma_distance_order(next_b, next_a, paths@[p]@[cursors@[p] as int]);
                                    }
                                }
                                best = Some(j);
                            }
                        }
                    } else if cursors[j] < paths[j].len() { best = Some(j); }
                    else { best = None; }
                },
            }
            j += 1;
        }
        match best {
            Some(a) => {
                if cursors[a] < paths[a].len() {
                    let key = paths[a][cursors[a]];
                    let ghost before = cursors@;
                    let ghost previous_out = out@;
                    proof {
                        lemma_pop_minimum(paths@, before, a);
                        lemma_advance_cursor(paths@, before, a as int);
                    }
                    let next = cursors[a] + 1;
                    out.push(key);
                    cursors.set(a, next);
                    proof {
                        assert(out@.drop_last() =~= previous_out);
                        assert forall|value: Distance| #![auto] all_results(paths@, value)
                            == (out@.contains(value) || remaining(paths@, cursors@, value)) by {
                            super::model::lemma_contains_drop_last(out@, value);
                            assert(remaining(paths@, before, value)
                                == (value == key || remaining(paths@, cursors@, value)));
                        }
                    }
                } else {
                    proof { assert forall|key: Distance| !remaining(paths@, cursors@, key) by {}; }
                    return out;
                }
            },
            None => {
                proof { assert forall|key: Distance| !remaining(paths@, cursors@, key) by {}; }
                return out;
            },
        }
    }
}

} // verus!
