//! Atomic single-path closest-peer lookup, including discovery and callbacks.
//! Distances are already-computed SHA256/XOR keys; hashing is a host adapter.
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub struct Distance { pub words: [u64; 4] }

pub open spec fn distance_lt(a: Distance, b: Distance) -> bool {
    a.words[0] < b.words[0]
    || (a.words[0] == b.words[0] && a.words[1] < b.words[1])
    || (a.words[0] == b.words[0] && a.words[1] == b.words[1] && a.words[2] < b.words[2])
    || (a.words[0] == b.words[0] && a.words[1] == b.words[1]
        && a.words[2] == b.words[2] && a.words[3] < b.words[3])
}

impl Distance {
    pub fn equal(&self, other: &Distance) -> (r: bool)
        ensures r == (*self == *other),
    {
        let equal = self.words[0] == other.words[0] && self.words[1] == other.words[1]
            && self.words[2] == other.words[2] && self.words[3] == other.words[3];
        proof {
            if equal {
                assert(self.words@ =~= other.words@);
                assert(self.words == other.words);
            }
        }
        equal
    }

    pub fn less(&self, other: &Distance) -> (r: bool)
        ensures r == distance_lt(*self, *other),
    {
        if self.words[0] != other.words[0] { return self.words[0] < other.words[0]; }
        if self.words[1] != other.words[1] { return self.words[1] < other.words[1]; }
        if self.words[2] != other.words[2] { return self.words[2] < other.words[2]; }
        self.words[3] < other.words[3]
    }
}

pub proof fn lemma_distance_order(a: Distance, b: Distance, c: Distance)
    ensures
        !distance_lt(a, a),
        distance_lt(a, b) ==> !distance_lt(b, a),
        distance_lt(a, b) && distance_lt(b, c) ==> distance_lt(a, c),
        !distance_lt(a, b) && !distance_lt(b, a) ==> a == b,
        a != b ==> distance_lt(a, b) || distance_lt(b, a),
{
    if !distance_lt(a, b) && !distance_lt(b, a) {
        assert(a.words@ =~= b.words@);
        assert(a.words == b.words);
    }
}

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum PeerState { NotContacted, Waiting(u64), Unresponsive, Succeeded, Failed }

pub struct State {
    pub keys: Seq<Distance>,
    pub peers: Seq<PeerState>,
    pub num_waiting: nat,
    pub finished: bool,
    pub k: nat,
    pub alpha: nat,
    pub stalled: bool,
    // Canonical 0 in Stalled (which has no upstream counter). Finishing retains
    // these scalar mode fields, but finished takes precedence over both.
    pub no_progress: nat,
}

pub enum Action {
    Timeout { index: int, now: u64 },
    Contact { index: int, now: u64, timeout: u64 },
    Complete,
    Cancel,
    Success { peer: Distance, closer: Seq<Distance> },
    Failure { peer: Distance },
}

pub open spec fn waiting(p: PeerState) -> bool { matches!(p, PeerState::Waiting(_)) }
pub open spec fn resolved(p: PeerState) -> bool {
    matches!(p, PeerState::Succeeded | PeerState::Failed | PeerState::Unresponsive)
}
pub open spec fn accepts(p: PeerState) -> bool {
    waiting(p) || p == PeerState::Unresponsive
}
pub open spec fn ordered(keys: Seq<Distance>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> distance_lt(#[trigger] keys[i], #[trigger] keys[j])
}
pub open spec fn slot_at(keys: Seq<Distance>, key: Distance, i: int) -> bool {
    &&& 0 <= i <= keys.len()
    &&& forall|j: int| 0 <= j < i ==> distance_lt(#[trigger] keys[j], key)
    &&& forall|j: int| i <= j < keys.len() ==> !distance_lt(#[trigger] keys[j], key)
}
pub open spec fn slot(keys: Seq<Distance>, key: Distance) -> int {
    choose|i: int| slot_at(keys, key, i)
}
pub open spec fn insert_at<A>(s: Seq<A>, i: int, value: A) -> Seq<A> {
    Seq::new(s.len() + 1, |j: int| if j < i { s[j] } else if j == i { value } else { s[j - 1] })
}
pub open spec fn insert_keys(keys: Seq<Distance>, key: Distance) -> Seq<Distance> {
    if keys.contains(key) { keys } else { insert_at(keys, slot(keys, key), key) }
}
pub open spec fn insert_peers(keys: Seq<Distance>, peers: Seq<PeerState>, key: Distance) -> Seq<PeerState> {
    if keys.contains(key) { peers } else { insert_at(peers, slot(keys, key), PeerState::NotContacted) }
}
pub open spec fn count_waiting(peers: Seq<PeerState>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 }
    else { count_waiting(peers.drop_last()) + if waiting(peers.last()) { 1nat } else { 0nat } }
}
pub open spec fn count_success(peers: Seq<PeerState>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 }
    else { count_success(peers.drop_last()) + if peers.last() == PeerState::Succeeded { 1nat } else { 0nat } }
}
pub open spec fn count_uncontacted(peers: Seq<PeerState>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 }
    else { count_uncontacted(peers.drop_last()) + if peers.last() == PeerState::NotContacted { 1nat } else { 0nat } }
}
pub open spec fn wf(s: State) -> bool {
    &&& ordered(s.keys)
    &&& s.keys.len() == s.peers.len()
    &&& s.num_waiting == count_waiting(s.peers)
    &&& s.k > 0 && s.alpha > 0
    &&& if s.stalled { s.no_progress == 0 } else { s.no_progress < s.alpha }
}
pub open spec fn capacity(s: State) -> nat {
    if s.stalled && s.k > s.alpha { s.k } else { s.alpha }
}
pub open spec fn completion_ready(peers: Seq<PeerState>, k: nat) -> bool {
    (forall|j: int| 0 <= j < peers.len() ==> resolved(#[trigger] peers[j]))
    || exists|end: int| #![auto] 0 <= end <= peers.len()
        && count_success(peers.take(end)) >= k
        && (forall|j: int| 0 <= j < end ==> resolved(#[trigger] peers[j]))
}
pub open spec fn callback_index(s: State, peer: Distance) -> int { slot(s.keys, peer) }
pub open spec fn callback_ready(s: State, peer: Distance) -> bool {
    let i = callback_index(s, peer);
    !s.finished && 0 <= i < s.keys.len() && s.keys[i] == peer && accepts(s.peers[i])
}
pub open spec fn marked(s: State, peer: Distance, value: PeerState) -> State {
    let i = callback_index(s, peer);
    State {
        peers: s.peers.update(i, value),
        num_waiting: if waiting(s.peers[i]) { (s.num_waiting - 1) as nat } else { s.num_waiting },
        ..s
    }
}
/// Fixed before any discovery: kth known key, or the farthest known key.
pub open spec fn response_range(s: State) -> Distance {
    s.keys[if s.keys.len() >= s.k { s.k as int - 1 } else { s.keys.len() as int - 1 }]
}
pub open spec fn discovered(s: State, closer: Seq<Distance>) -> State
    decreases closer.len(),
{
    if closer.len() == 0 { s } else {
        let p = discovered(s, closer.drop_last());
        let key = closer.last();
        State { keys: insert_keys(p.keys, key), peers: insert_peers(p.keys, p.peers, key), ..p }
    }
}
/// This is deliberately OR, including progress from an undersized initial set
/// even if the response is empty or contains only existing keys.
pub open spec fn made_progress(s: State, closer: Seq<Distance>) -> bool {
    s.keys.len() < s.k || exists|i: int| 0 <= i < closer.len()
        && !s.keys.contains(#[trigger] closer[i]) && distance_lt(closer[i], response_range(s))
}
pub open spec fn success_state(s: State, peer: Distance, closer: Seq<Distance>) -> State {
    let d = discovered(marked(s, peer, PeerState::Succeeded), closer);
    let progress = made_progress(s, closer);
    let stalled = !progress && (s.stalled || s.no_progress + 1 >= s.alpha);
    State { stalled, no_progress: if progress || stalled { 0 } else { s.no_progress + 1 }, ..d }
}
pub open spec fn seed_keys(input: Seq<Distance>) -> Seq<Distance> {
    seed_prefix(input.take(if input.len() < 20 { input.len() as int } else { 20 }))
}
pub open spec fn seed_prefix(input: Seq<Distance>) -> Seq<Distance>
    decreases input.len(),
{
    if input.len() == 0 { Seq::empty() } else { insert_keys(seed_prefix(input.drop_last()), input.last()) }
}
pub open spec fn successful(keys: Seq<Distance>, peers: Seq<PeerState>) -> Seq<Distance>
    decreases peers.len(),
{
    if peers.len() == 0 { Seq::empty() } else {
        let prefix = successful(keys.drop_last(), peers.drop_last());
        if peers.last() == PeerState::Succeeded { prefix.push(keys.last()) } else { prefix }
    }
}
pub open spec fn result_keys(keys: Seq<Distance>, peers: Seq<PeerState>, k: nat) -> Seq<Distance> {
    let all = successful(keys, peers);
    all.take(if all.len() < k { all.len() as int } else { k as int })
}
pub open spec fn same_config(pre: State, post: State) -> bool {
    pre.k == post.k && pre.alpha == post.alpha
}
pub open spec fn same_mode(pre: State, post: State) -> bool {
    pre.stalled == post.stalled && pre.no_progress == post.no_progress
}
pub open spec fn step(pre: State, post: State, action: Action) -> bool {
    &&& same_config(pre, post)
    &&& match action {
        Action::Timeout { index, now } => {
            &&& !pre.finished && 0 <= index < pre.peers.len()
            &&& match pre.peers[index] { PeerState::Waiting(deadline) => now >= deadline, _ => false }
            &&& post == State { peers: pre.peers.update(index, PeerState::Unresponsive),
                num_waiting: (pre.num_waiting - 1) as nat, ..pre }
            &&& pre.num_waiting > 0
        },
        Action::Contact { index, now, timeout } => {
            &&& !pre.finished && 0 <= index < pre.peers.len()
            &&& pre.peers[index] == PeerState::NotContacted
            &&& pre.num_waiting < capacity(pre)
            &&& now as int + timeout as int <= u64::MAX
            &&& post == State { peers: pre.peers.update(index, PeerState::Waiting((now + timeout) as u64)),
                num_waiting: pre.num_waiting + 1, ..pre }
        },
        Action::Complete => !pre.finished && completion_ready(pre.peers, pre.k)
            && post == State { finished: true, ..pre },
        Action::Cancel => post == State { finished: true, ..pre },
        Action::Success { peer, closer } => callback_ready(pre, peer) && post == success_state(pre, peer, closer),
        Action::Failure { peer } => callback_ready(pre, peer) && post == marked(pre, peer, PeerState::Failed),
    }
}

pub proof fn lemma_count_bounds(peers: Seq<PeerState>)
    ensures count_waiting(peers) <= peers.len(), count_success(peers) <= peers.len(), count_uncontacted(peers) <= peers.len(),
    decreases peers.len(),
{
    if peers.len() > 0 { lemma_count_bounds(peers.drop_last()); }
}
pub proof fn lemma_count_update(peers: Seq<PeerState>, index: int, value: PeerState)
    requires 0 <= index < peers.len(),
    ensures
        count_waiting(peers.update(index, value)) as int == count_waiting(peers) as int
            - (if waiting(peers[index]) { 1int } else { 0int }) + (if waiting(value) { 1int } else { 0int }),
        count_uncontacted(peers.update(index, value)) as int == count_uncontacted(peers) as int
            - (if peers[index] == PeerState::NotContacted { 1int } else { 0int })
            + (if value == PeerState::NotContacted { 1int } else { 0int }),
    decreases peers.len(),
{
    let changed = peers.update(index, value);
    if index == peers.len() - 1 { assert(changed.drop_last() =~= peers.drop_last()); }
    else {
        assert(changed.drop_last() =~= peers.drop_last().update(index, value));
        lemma_count_update(peers.drop_last(), index, value);
    }
}
pub proof fn lemma_count_insert(peers: Seq<PeerState>, index: int)
    requires 0 <= index <= peers.len(),
    ensures count_waiting(insert_at(peers, index, PeerState::NotContacted)) == count_waiting(peers),
        count_uncontacted(insert_at(peers, index, PeerState::NotContacted)) == count_uncontacted(peers) + 1,
    decreases peers.len(),
{
    let changed = insert_at(peers, index, PeerState::NotContacted);
    reveal_with_fuel(count_waiting, 2);
    reveal_with_fuel(count_uncontacted, 2);
    assert(changed.len() == peers.len() + 1);
    if index == peers.len() {
        assert(changed.drop_last() =~= peers);
        assert(changed.last() == PeerState::NotContacted);
    } else {
        assert(changed.drop_last() =~= insert_at(peers.drop_last(), index, PeerState::NotContacted));
        assert(changed.last() == peers.last());
        lemma_count_insert(peers.drop_last(), index);
    }
}
pub proof fn lemma_waiting_positive(peers: Seq<PeerState>, index: int)
    requires 0 <= index < peers.len(), waiting(peers[index]),
    ensures count_waiting(peers) > 0,
{
    lemma_count_update(peers, index, PeerState::Failed);
}
pub proof fn lemma_prefix_extend(peers: Seq<PeerState>, end: int)
    requires 0 <= end < peers.len(),
    ensures count_success(peers.take(end + 1)) == count_success(peers.take(end))
        + if peers[end] == PeerState::Succeeded { 1nat } else { 0nat },
{
    assert(peers.take(end + 1).drop_last() =~= peers.take(end));
    assert(peers.take(end + 1).last() == peers[end]);
}
pub proof fn lemma_slot_unique(keys: Seq<Distance>, key: Distance, i: int)
    requires slot_at(keys, key, i),
    ensures slot(keys, key) == i,
{
    assert(exists|j: int| slot_at(keys, key, j));
    let j = slot(keys, key);
    if i < j { assert(distance_lt(keys[i], key)); assert(!distance_lt(keys[i], key)); }
    if j < i { assert(distance_lt(keys[j], key)); assert(!distance_lt(keys[j], key)); }
}
pub proof fn lemma_slot_exists(keys: Seq<Distance>, key: Distance)
    requires ordered(keys),
    ensures slot_at(keys, key, slot(keys, key)),
    decreases keys.len(),
{
    if keys.len() == 0 { assert(slot_at(keys, key, 0)); }
    else {
        lemma_slot_exists(keys.drop_last(), key);
        let i = slot(keys.drop_last(), key);
        if distance_lt(keys.last(), key) {
            assert forall|j: int| 0 <= j < keys.len() implies distance_lt(#[trigger] keys[j], key) by {
                if j < keys.len() - 1 { lemma_distance_order(keys[j], keys.last(), key); }
            }
            assert(slot_at(keys, key, keys.len() as int));
        } else {
            assert forall|j: int| 0 <= j < i implies distance_lt(#[trigger] keys[j], key) by {
                assert(keys.drop_last()[j] == keys[j]);
                assert(distance_lt(keys.drop_last()[j], key));
            }
            assert forall|j: int| i <= j < keys.len() implies !distance_lt(#[trigger] keys[j], key) by {
                if j < keys.len() - 1 {
                    assert(keys.drop_last()[j] == keys[j]);
                    assert(!distance_lt(keys.drop_last()[j], key));
                } else { assert(keys[j] == keys.last()); }
            }
            assert(slot_at(keys, key, i));
        }
    }
}
pub proof fn lemma_insert(keys: Seq<Distance>, peers: Seq<PeerState>, key: Distance)
    requires ordered(keys), keys.len() == peers.len(),
    ensures
        ordered(insert_keys(keys, key)), insert_keys(keys, key).len() == insert_peers(keys, peers, key).len(),
        count_waiting(insert_peers(keys, peers, key)) == count_waiting(peers),
        forall|d: Distance| #![auto] insert_keys(keys, key).contains(d) == (keys.contains(d) || d == key),
        forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() ==> exists|j: int| #![auto] 0 <= j < insert_keys(keys, key).len()
            && insert_keys(keys, key)[j] == keys[i] && insert_peers(keys, peers, key)[j] == peers[i],
{
    lemma_slot_exists(keys, key);
    if !keys.contains(key) {
        let n = slot(keys, key);
        lemma_count_insert(peers, n);
        assert forall|j: int| n <= j < keys.len() implies distance_lt(key, #[trigger] keys[j]) by {
            lemma_distance_order(key, keys[j], key);
            assert(keys.contains(keys[j]));
        }
        assert forall|i: int, j: int| 0 <= i < j < insert_keys(keys, key).len()
            implies distance_lt(#[trigger] insert_keys(keys, key)[i], #[trigger] insert_keys(keys, key)[j]) by {
            if i == n { } else if j == n { }
            else {
                let a = if i < n { i } else { i - 1 };
                let b = if j < n { j } else { j - 1 };
                assert(0 <= a < b < keys.len());
            }
        }
        assert forall|d: Distance| #![auto] insert_keys(keys, key).contains(d) == (keys.contains(d) || d == key) by {
            if insert_keys(keys, key).contains(d) {
                let j = choose|j: int| 0 <= j < insert_keys(keys, key).len() && insert_keys(keys, key)[j] == d;
                if j != n { assert(keys.contains(d)); }
            }
            if keys.contains(d) {
                let j = choose|j: int| 0 <= j < keys.len() && keys[j] == d;
                let t = if j < n { j } else { j + 1 };
                assert(insert_keys(keys, key)[t] == d);
            }
            if d == key { assert(insert_keys(keys, key)[n] == d); }
        }
        assert forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() implies exists|j: int| #![auto] 0 <= j < insert_keys(keys, key).len()
            && insert_keys(keys, key)[j] == keys[i] && insert_peers(keys, peers, key)[j] == peers[i] by {
            let j = if i < n { i } else { i + 1 };
            assert(0 <= j < insert_keys(keys, key).len()
                && insert_keys(keys, key)[j] == keys[i] && insert_peers(keys, peers, key)[j] == peers[i]);
        }
    } else {
        assert forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() implies exists|j: int| #![auto] 0 <= j < insert_keys(keys, key).len()
            && insert_keys(keys, key)[j] == keys[i] && insert_peers(keys, peers, key)[j] == peers[i] by {
            assert(0 <= i < insert_keys(keys, key).len()
                && insert_keys(keys, key)[i] == keys[i] && insert_peers(keys, peers, key)[i] == peers[i]);
        }
    }
}
pub proof fn lemma_contains_drop_last<A>(items: Seq<A>, value: A)
    requires items.len() > 0,
    ensures items.contains(value) == (items.drop_last().contains(value) || items.last() == value),
{
    if items.contains(value) {
        let i = choose|i: int| 0 <= i < items.len() && items[i] == value;
        if i < items.len() - 1 {
            assert(items.drop_last()[i] == value);
            assert(items.drop_last().contains(value));
        } else { assert(items.last() == value); }
    }
    if items.drop_last().contains(value) {
        let i = choose|i: int| 0 <= i < items.drop_last().len() && items.drop_last()[i] == value;
        assert(items[i] == value);
        assert(items.contains(value));
    }
    if items.last() == value {
        assert(items[items.len() as int - 1] == value);
        assert(items.contains(value));
    }
}

pub proof fn lemma_discovered_push(s: State, closer: Seq<Distance>, key: Distance)
    ensures discovered(s, closer.push(key)) == (State {
        keys: insert_keys(discovered(s, closer).keys, key),
        peers: insert_peers(discovered(s, closer).keys, discovered(s, closer).peers, key),
        ..discovered(s, closer)
    }),
{
    assert(closer.push(key).drop_last() =~= closer);
    assert(closer.push(key).last() == key);
}

pub proof fn lemma_discovered(s: State, closer: Seq<Distance>)
    requires wf(s),
    ensures wf(discovered(s, closer)),
        discovered(s, closer).num_waiting == s.num_waiting,
        discovered(s, closer).finished == s.finished,
        discovered(s, closer).k == s.k, discovered(s, closer).alpha == s.alpha,
        discovered(s, closer).stalled == s.stalled, discovered(s, closer).no_progress == s.no_progress,
        forall|key: Distance| #![auto] discovered(s, closer).keys.contains(key) == (s.keys.contains(key) || closer.contains(key)),
        forall|i: int| #![trigger s.keys[i]] 0 <= i < s.keys.len() ==> exists|j: int| 0 <= j < discovered(s, closer).keys.len()
            && discovered(s, closer).keys[j] == s.keys[i] && discovered(s, closer).peers[j] == s.peers[i],
    decreases closer.len(),
{
    if closer.len() > 0 {
        lemma_discovered(s, closer.drop_last());
        let p = discovered(s, closer.drop_last());
        lemma_insert(p.keys, p.peers, closer.last());
        assert forall|key: Distance| #![auto] discovered(s, closer).keys.contains(key) == (s.keys.contains(key) || closer.contains(key)) by {
            lemma_contains_drop_last(closer, key);
        }
        assert forall|i: int| #![trigger s.keys[i]] 0 <= i < s.keys.len() implies exists|j: int| 0 <= j < discovered(s, closer).keys.len()
            && discovered(s, closer).keys[j] == s.keys[i] && discovered(s, closer).peers[j] == s.peers[i] by {
            let t = choose|t: int| 0 <= t < p.keys.len() && p.keys[t] == s.keys[i] && p.peers[t] == s.peers[i];
            let j = choose|j: int| #![auto] 0 <= j < insert_keys(p.keys, closer.last()).len()
                && insert_keys(p.keys, closer.last())[j] == p.keys[t]
                && insert_peers(p.keys, p.peers, closer.last())[j] == p.peers[t];
            assert(0 <= j < discovered(s, closer).keys.len()
                && discovered(s, closer).keys[j] == s.keys[i] && discovered(s, closer).peers[j] == s.peers[i]);
        }
    } else {
        assert forall|i: int| #![trigger s.keys[i]] 0 <= i < s.keys.len() implies exists|j: int| 0 <= j < discovered(s, closer).keys.len()
            && discovered(s, closer).keys[j] == s.keys[i] && discovered(s, closer).peers[j] == s.peers[i] by {
            assert(0 <= i < discovered(s, closer).keys.len()
                && discovered(s, closer).keys[i] == s.keys[i] && discovered(s, closer).peers[i] == s.peers[i]);
        }
    }
}
pub proof fn lemma_marked(s: State, peer: Distance, value: PeerState)
    requires wf(s), callback_ready(s, peer), value == PeerState::Succeeded || value == PeerState::Failed,
    ensures wf(marked(s, peer, value)), count_uncontacted(marked(s, peer, value).peers) == count_uncontacted(s.peers),
{
    let i = callback_index(s, peer);
    lemma_count_update(s.peers, i, value);
    if waiting(s.peers[i]) { lemma_waiting_positive(s.peers, i); }
}
pub proof fn lemma_step_preserves_wf(pre: State, post: State, action: Action)
    requires wf(pre), step(pre, post, action),
    ensures wf(post),
{
    match action {
        Action::Timeout { index, .. } => lemma_count_update(pre.peers, index, PeerState::Unresponsive),
        Action::Contact { index, now, timeout } => lemma_count_update(pre.peers, index, PeerState::Waiting((now + timeout) as u64)),
        Action::Success { peer, closer } => {
            lemma_marked(pre, peer, PeerState::Succeeded);
            lemma_discovered(marked(pre, peer, PeerState::Succeeded), closer);
        },
        Action::Failure { peer } => lemma_marked(pre, peer, PeerState::Failed),
        _ => {},
    }
}
/// Identity, not vector rank, survives insertion; no existing contacted identity
/// can ever acquire NotContacted again under any lifecycle action.
pub proof fn lemma_no_recontact(pre: State, post: State, action: Action, index: int)
    requires wf(pre), step(pre, post, action), 0 <= index < pre.keys.len(), pre.peers[index] != PeerState::NotContacted,
    ensures exists|j: int| 0 <= j < post.keys.len() && post.keys[j] == pre.keys[index]
        && post.peers[j] != PeerState::NotContacted,
{
    match action {
        Action::Success { peer, closer } => {
            lemma_marked(pre, peer, PeerState::Succeeded);
            let m = marked(pre, peer, PeerState::Succeeded);
            lemma_discovered(m, closer);
            let j = choose|j: int| 0 <= j < discovered(m, closer).keys.len()
                && discovered(m, closer).keys[j] == m.keys[index] && discovered(m, closer).peers[j] == m.peers[index];
            assert(post.keys[j] == pre.keys[index] && post.peers[j] != PeerState::NotContacted);
        },
        _ => {
            assert(0 <= index < post.keys.len());
            assert(post.keys[index] == pre.keys[index] && post.peers[index] != PeerState::NotContacted);
        },
    }
}
pub proof fn theorem_completion(pre: State, post: State)
    requires step(pre, post, Action::Complete),
    ensures completion_ready(post.peers, post.k),
{}
/// Only an accepted success can extend the known identity set.
pub proof fn theorem_discovery(pre: State, post: State, action: Action, key: Distance)
    requires wf(pre), step(pre, post, action), post.keys.contains(key), !pre.keys.contains(key),
    ensures match action { Action::Success { peer, closer } => callback_ready(pre, peer) && closer.contains(key), _ => false },
{
    if let Action::Success { peer, closer } = action {
        lemma_marked(pre, peer, PeerState::Succeeded);
        lemma_discovered(marked(pre, peer, PeerState::Succeeded), closer);
    }
}

} // verus!
