//! Routing bucket refinement of kbucket/{bucket,entry}.rs. `split == len`
//! represents upstream `first_connected_pos == None`; other values represent
//! `Some(split)`. Identity is the complete SHA256 key, never vector rank.
//! Time advances outside the bucket; only Access applies an expired candidate.
use vstd::prelude::*;
use super::model::{Distance, insert_at};

#[path = "routing_geometry.rs"]
pub mod geometry;
#[path = "routing_addresses.rs"]
pub mod addresses;
#[path = "routing_nearest.rs"]
pub mod nearest;
#[path = "routing_population.rs"]
pub mod population;

verus! {

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub struct Pending { pub key: Distance, pub connected: bool, pub deadline: u64 }
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Outcome { Unchanged, Inserted, Full, Pending(Distance), Applied(Distance, Option<Distance>) }
pub struct State {
    pub keys: Seq<Distance>, pub split: nat, pub pending: Option<Pending>,
    pub capacity: nat, pub timeout: u64,
}
pub enum Action {
    Insert { key: Distance, connected: bool, now: u64 },
    Update { index: int, connected: bool },
    Remove { index: int },
    UpdatePending { connected: bool },
    RemovePending,
    Access { now: u64 },
}
pub enum Write {
    Insert { index: int, key: Distance },
    Remove { index: int },
    Split { count: nat },
    Pending { value: Option<Pending> },
}
pub struct Segment { pub action: Action, pub writes: Seq<Write>, pub outcome: Outcome }

pub open spec fn unique(keys: Seq<Distance>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> #[trigger] keys[i] != #[trigger] keys[j]
}
pub open spec fn wf(s: State) -> bool {
    &&& s.capacity > 0
    &&& s.keys.len() <= s.capacity
    &&& s.split <= s.keys.len()
    &&& unique(s.keys)
    &&& match s.pending { Some(p) => !s.keys.contains(p.key), None => true }
}
pub open spec fn erase<A>(s: Seq<A>, index: int) -> Seq<A> {
    s.take(index) + s.skip(index + 1)
}
pub open spec fn absent(s: State, key: Distance) -> bool {
    !s.keys.contains(key) && match s.pending { Some(p) => p.key != key, None => true }
}
pub open spec fn connected(s: State, i: int) -> bool { s.split <= i < s.keys.len() }
pub open spec fn room_insert(s: State, key: Distance, status: bool) -> State {
    State { keys: insert_at(s.keys, if status { s.keys.len() as int } else { s.split as int }, key),
        split: if status { s.split } else { s.split + 1 }, ..s }
}
pub open spec fn removed(s: State, i: int) -> State {
    State { keys: erase(s.keys, i), split: if i < s.split { (s.split - 1) as nat } else { s.split }, ..s }
}
pub open spec fn inserted(s: State, key: Distance, status: bool, now: u64) -> State {
    if s.keys.len() < s.capacity { room_insert(s, key, status) }
    else if status && s.split > 0 && s.pending.is_none() {
        State { pending: Some(Pending { key, connected: true, deadline: (now + s.timeout) as u64 }), ..s }
    } else { s }
}
pub open spec fn insert_outcome(s: State, key: Distance, status: bool) -> Outcome {
    if s.keys.len() < s.capacity { Outcome::Inserted }
    else if status && s.split > 0 && s.pending.is_none() { Outcome::Pending(s.keys[0]) }
    else { Outcome::Full }
}
pub open spec fn updated(s: State, i: int, status: bool) -> State {
    let r = removed(s, i);
    room_insert(State { pending: if i == 0 && status { None } else { s.pending }, ..r }, s.keys[i], status)
}
pub open spec fn due(s: State, now: u64) -> bool {
    match s.pending { Some(p) => now >= p.deadline, None => false }
}
pub open spec fn accessed(s: State, now: u64) -> State {
    if !due(s, now) { s } else {
        let p = s.pending.unwrap();
        let cleared = State { pending: None, ..s };
        if s.keys.len() < s.capacity { room_insert(cleared, p.key, p.connected) }
        else if s.split == 0 { cleared }
        else { room_insert(removed(cleared, 0), p.key, p.connected) }
    }
}
pub open spec fn access_outcome(s: State, now: u64) -> Outcome {
    if !due(s, now) { Outcome::Unchanged }
    else if s.keys.len() < s.capacity { Outcome::Applied(s.pending.unwrap().key, None) }
    else if s.split == 0 { Outcome::Unchanged }
    else { Outcome::Applied(s.pending.unwrap().key, Some(s.keys[0])) }
}
pub open spec fn enabled(s: State, action: Action) -> bool {
    match action {
        Action::Insert { key, connected, now } => absent(s, key) && now as int + s.timeout as int <= u64::MAX,
        Action::Update { index, .. } | Action::Remove { index } => 0 <= index < s.keys.len(),
        _ => true,
    }
}
pub open spec fn transition(s: State, action: Action) -> State {
    match action {
        Action::Insert { key, connected, now } => inserted(s, key, connected, now),
        Action::Update { index, connected } => updated(s, index, connected),
        Action::Remove { index } => removed(s, index),
        Action::UpdatePending { connected } => State { pending: match s.pending {
            Some(p) => Some(Pending { connected, ..p }), None => None }, ..s },
        Action::RemovePending => State { pending: None, ..s },
        Action::Access { now } => accessed(s, now),
    }
}
pub open spec fn result(s: State, action: Action) -> Outcome {
    match action {
        Action::Insert { key, connected, .. } => insert_outcome(s, key, connected),
        Action::Access { now } => access_outcome(s, now),
        _ => Outcome::Unchanged,
    }
}
pub open spec fn step(s: State, next: State, action: Action, outcome: Outcome) -> bool {
    enabled(s, action) && next == transition(s, action) && outcome == result(s, action)
}
pub open spec fn apply_write(s: State, w: Write) -> State {
    match w {
        Write::Insert { index, key } => State { keys: insert_at(s.keys, index, key), ..s },
        Write::Remove { index } => State { keys: erase(s.keys, index), ..s },
        Write::Split { count } => State { split: count, ..s },
        Write::Pending { value } => State { pending: value, ..s },
    }
}
pub open spec fn apply_writes(s: State, writes: Seq<Write>) -> State
    decreases writes.len(),
{
    if writes.len() == 0 { s } else { apply_write(apply_writes(s, writes.drop_last()), writes.last()) }
}
pub proof fn lemma_push_write(s: State, ws: Seq<Write>, w: Write)
    ensures apply_writes(s, ws.push(w)) == apply_write(apply_writes(s, ws), w),
{
    assert(ws.push(w).drop_last() =~= ws);
}
pub proof fn lemma_single_write(s: State, w: Write)
    ensures apply_writes(s, seq![w]) == apply_write(s, w),
{
    reveal_with_fuel(apply_writes, 2);
    assert(seq![w].last() == w);
    assert(seq![w].drop_last() =~= Seq::<Write>::empty());
}
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial } else { apply_writes(replay(initial, log.drop_last()), log.last().writes) }
}
pub open spec fn valid_log(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) } else {
        let s = replay(initial, log.drop_last());
        valid_log(initial, log.drop_last()) && step(s, replay(initial, log), log.last().action, log.last().outcome)
    }
}
pub proof fn lemma_append(s: State, a: Seq<Write>, b: Seq<Write>)
    ensures apply_writes(s, a + b) == apply_writes(apply_writes(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); }
    else { assert((a + b).drop_last() =~= a + b.drop_last()); lemma_append(s, a, b.drop_last()); }
}
pub proof fn lemma_insert_keys(keys: Seq<Distance>, i: int, key: Distance)
    requires unique(keys), 0 <= i <= keys.len(), !keys.contains(key),
    ensures unique(insert_at(keys, i, key)), insert_at(keys, i, key).len() == keys.len() + 1,
        forall|k: Distance| #![auto] insert_at(keys, i, key).contains(k) == (keys.contains(k) || k == key),
{
    let next = insert_at(keys, i, key);
    assert forall|a: int, b: int| 0 <= a < b < next.len() implies #[trigger] next[a] != #[trigger] next[b] by {
        if a == i { assert(!keys.contains(key)); }
        else if b == i { assert(!keys.contains(key)); }
        else {
            let x = if a < i { a } else { a - 1 };
            let y = if b < i { b } else { b - 1 };
            assert(0 <= x < y < keys.len());
        }
    }
    assert forall|k: Distance| next.contains(k) == (keys.contains(k) || k == key) by {
        if next.contains(k) {
            let j = choose|j: int| 0 <= j < next.len() && next[j] == k;
            if j != i { assert(keys.contains(k)); }
        }
        if keys.contains(k) {
            let j = choose|j: int| 0 <= j < keys.len() && keys[j] == k;
            assert(next[if j < i { j } else { j + 1 }] == k);
        }
        if k == key { assert(next[i] == key); }
    }
}
pub proof fn lemma_erase_keys(keys: Seq<Distance>, i: int)
    requires unique(keys), 0 <= i < keys.len(),
    ensures unique(erase(keys, i)), erase(keys, i).len() + 1 == keys.len(),
        forall|k: Distance| #![auto] erase(keys, i).contains(k) == (keys.contains(k) && k != keys[i]),
{
    let next = erase(keys, i);
    assert forall|a: int, b: int| 0 <= a < b < next.len() implies #[trigger] next[a] != #[trigger] next[b] by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(next[a] == keys[x] && next[b] == keys[y]);
    }
    assert forall|k: Distance| next.contains(k) == (keys.contains(k) && k != keys[i]) by {
        if next.contains(k) {
            let j = choose|j: int| 0 <= j < next.len() && next[j] == k;
            let x = if j < i { j } else { j + 1 };
            assert(next[j] == keys[x]);
            if x < i { assert(keys[x] != keys[i]); }
            else { assert(keys[i] != keys[x]); }
        }
        if keys.contains(k) && k != keys[i] {
            let j = choose|j: int| 0 <= j < keys.len() && keys[j] == k;
            assert(next[if j < i { j } else { j - 1 }] == k);
        }
    }
}
pub proof fn lemma_room(s: State, key: Distance, status: bool)
    requires wf(s), s.keys.len() < s.capacity, absent(s, key),
    ensures wf(room_insert(s, key, status)),
{
    lemma_insert_keys(s.keys, if status { s.keys.len() as int } else { s.split as int }, key);
}
pub proof fn lemma_remove(s: State, i: int)
    requires wf(s), 0 <= i < s.keys.len(),
    ensures wf(removed(s, i)), !removed(s, i).keys.contains(s.keys[i]),
{
    lemma_erase_keys(s.keys, i);
}
pub proof fn lemma_preserves(s: State, action: Action)
    requires wf(s), enabled(s, action),
    ensures wf(transition(s, action)),
{
    match action {
        Action::Insert { key, connected, now } => {
            if s.keys.len() < s.capacity { lemma_room(s, key, connected); }
        },
        Action::Remove { index } => lemma_remove(s, index),
        Action::Update { index, connected } => {
            lemma_remove(s, index);
            let r = State { pending: if index == 0 && connected { None } else { s.pending }, ..removed(s, index) };
            lemma_room(r, s.keys[index], connected);
        },
        Action::Access { now } => {
            if due(s, now) {
                let p = s.pending.unwrap();
                let cleared = State { pending: None, ..s };
                if s.keys.len() < s.capacity { lemma_room(cleared, p.key, p.connected); }
                else if s.split > 0 {
                    lemma_remove(cleared, 0);
                    lemma_room(removed(cleared, 0), p.key, p.connected);
                }
            }
        },
        _ => {},
    }
}
pub open spec fn partitioned(s: State, local: Distance, index: int) -> bool {
    &&& 0 <= index < 256
    &&& forall|key: Distance| #![auto] s.keys.contains(key) ==> geometry::in_bucket(geometry::xor(local, key), index)
    &&& match s.pending {
        Some(p) => geometry::in_bucket(geometry::xor(local, p.key), index),
        None => true,
    }
}
pub proof fn lemma_room_partition(s: State, local: Distance, index: int, key: Distance, status: bool)
    requires wf(s), partitioned(s, local, index), s.keys.len() < s.capacity, absent(s, key),
        geometry::in_bucket(geometry::xor(local, key), index),
    ensures partitioned(room_insert(s, key, status), local, index),
{
    lemma_insert_keys(s.keys, if status { s.keys.len() as int } else { s.split as int }, key);
    assert forall|k: Distance| #![auto] room_insert(s, key, status).keys.contains(k) implies
        geometry::in_bucket(geometry::xor(local, k), index) by {
        assert(s.keys.contains(k) || k == key);
    }
}
pub proof fn lemma_remove_partition(s: State, local: Distance, index: int, i: int)
    requires wf(s), partitioned(s, local, index), 0 <= i < s.keys.len(),
    ensures partitioned(removed(s, i), local, index),
{
    lemma_erase_keys(s.keys, i);
    assert forall|k: Distance| #![auto] removed(s, i).keys.contains(k) implies
        geometry::in_bucket(geometry::xor(local, k), index) by {
        assert(s.keys.contains(k));
    }
}
pub proof fn theorem_partition_preserved(s: State, action: Action, local: Distance, index: int)
    requires wf(s), enabled(s, action), partitioned(s, local, index),
        match action { Action::Insert { key, .. } => geometry::in_bucket(geometry::xor(local, key), index), _ => true },
    ensures partitioned(transition(s, action), local, index),
{
    match action {
        Action::Insert { key, connected, .. } => {
            if s.keys.len() < s.capacity { lemma_room_partition(s, local, index, key, connected); }
        },
        Action::Remove { index: i } => lemma_remove_partition(s, local, index, i),
        Action::Update { index: i, connected } => {
            lemma_remove(s, i);
            lemma_remove_partition(s, local, index, i);
            assert(s.keys.contains(s.keys[i]));
            let r = State { pending: if i == 0 && connected { None } else { s.pending }, ..removed(s, i) };
            lemma_room_partition(r, local, index, s.keys[i], connected);
        },
        Action::Access { now } => {
            if due(s, now) {
                let p = s.pending.unwrap();
                let cleared = State { pending: None, ..s };
                if s.keys.len() < s.capacity { lemma_room_partition(cleared, local, index, p.key, p.connected); }
                else if s.split > 0 {
                    lemma_remove(cleared, 0);
                    lemma_remove_partition(cleared, local, index, 0);
                    lemma_room_partition(removed(cleared, 0), local, index, p.key, p.connected);
                }
            }
        },
        _ => {},
    }
}
/// Nontrivial capacity/uniqueness invariants hold after every committed action,
/// not necessarily between the actual vector and split writes in a segment.
pub proof fn theorem_replay(initial: State, log: Seq<Segment>)
    requires valid_log(initial, log),
    ensures wf(replay(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        theorem_replay(initial, log.drop_last());
        lemma_preserves(replay(initial, log.drop_last()), log.last().action);
    }
}
/// Automatic replacement retains every currently connected resident. Explicit
/// remove and status demotion are deliberately not covered by this theorem.
pub proof fn theorem_connected_retained(s: State, now: u64, i: int)
    requires wf(s), 0 <= i < s.keys.len(), connected(s, i),
    ensures accessed(s, now).keys.contains(s.keys[i]),
        exists|j: int| #![auto] connected(accessed(s, now), j) && accessed(s, now).keys[j] == s.keys[i],
{
    if due(s, now) {
        let p = s.pending.unwrap();
        let cleared = State { pending: None, ..s };
        if s.keys.len() < s.capacity {
            lemma_insert_keys(s.keys, if p.connected { s.keys.len() as int } else { s.split as int }, p.key);
            let j = if p.connected { i } else { i + 1 };
            assert(connected(accessed(s, now), j) && accessed(s, now).keys[j] == s.keys[i]);
        } else if s.split > 0 {
            lemma_erase_keys(s.keys, 0);
            lemma_insert_keys(erase(s.keys, 0), if p.connected { s.keys.len() as int - 1 } else { s.split as int - 1 }, p.key);
            let j = if p.connected { i - 1 } else { i };
            assert(connected(accessed(s, now), j) && accessed(s, now).keys[j] == s.keys[i]);
        } else {
            assert(connected(accessed(s, now), i) && accessed(s, now).keys[i] == s.keys[i]);
        }
    }
    else { assert(connected(accessed(s, now), i) && accessed(s, now).keys[i] == s.keys[i]); }
}
pub proof fn theorem_pending_deadline(s: State, now: u64)
    requires wf(s),
    ensures !due(s, now) ==> accessed(s, now) == s,
        due(s, now) ==> accessed(s, now).pending.is_none(),
        match access_outcome(s, now) { Outcome::Applied(_, Some(key)) => key == s.keys[0] && s.split > 0, _ => true },
{}
pub proof fn theorem_reconnect(s: State, i: int)
    requires wf(s), 0 <= i < s.keys.len(),
    ensures updated(s, i, true).keys.contains(s.keys[i]),
        updated(s, i, true).keys.last() == s.keys[i],
        i == 0 ==> updated(s, i, true).pending.is_none(),
{
    lemma_erase_keys(s.keys, i);
    lemma_insert_keys(erase(s.keys, i), s.keys.len() as int - 1, s.keys[i]);
    assert(updated(s, i, true).keys[s.keys.len() as int - 1] == s.keys[i]);
    assert(updated(s, i, true).keys.contains(s.keys[i]));
}

pub struct Bucket {
    pub keys: Vec<Distance>, pub split: usize, pub pending: Option<Pending>,
    pub capacity: usize, pub timeout: u64,
    pub initial: Ghost<State>, pub log: Ghost<Seq<Segment>>,
}
impl Bucket {
    pub open spec fn view(&self) -> State {
        State { keys: self.keys@, split: self.split as nat, pending: self.pending,
            capacity: self.capacity as nat, timeout: self.timeout }
    }
    pub open spec fn inv(&self) -> bool {
        wf(self.view()) && valid_log(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.view()
    }
    pub fn new(capacity: usize, timeout: u64) -> (r: Self)
        requires capacity > 0,
        ensures r.inv(), r.keys.len() == 0, r.pending.is_none(), r.capacity == capacity, r.timeout == timeout,
    {
        let keys = Vec::new();
        let ghost initial = State { keys: Seq::empty(), split: 0, pending: None, capacity: capacity as nat, timeout };
        Bucket { keys, split: 0, pending: None, capacity, timeout, initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }
    pub fn find(&self, key: Distance) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.keys.len() && self.keys@[i as int] == key,
            None => !self.keys@.contains(key) },
    {
        let mut i = 0;
        while i < self.keys.len()
            invariant i <= self.keys.len(), forall|j: int| 0 <= j < i ==> self.keys@[j] != key,
            decreases self.keys.len() - i,
        {
            if self.keys[i].equal(&key) { return Some(i); }
            i += 1;
        }
        None
    }
    fn room(&mut self, key: Distance, status: bool) -> (writes: Ghost<Seq<Write>>)
        requires wf(old(self).view()), old(self).keys.len() < old(self).capacity, absent(old(self).view(), key),
        ensures self.view() == room_insert(old(self).view(), key, status), wf(self.view()),
            apply_writes(old(self).view(), writes@) == self.view(),
            self.initial == old(self).initial, self.log == old(self).log,
    {
        let ghost pre = self.view();
        let i = if status { self.keys.len() } else { self.split };
        self.keys.insert(i, key);
        let ghost writes = seq![Write::Insert { index: i as int, key }];
        if !status { self.split += 1; }
        let ghost writes = if status { writes } else { writes.push(Write::Split { count: self.split as nat }) };
        proof {
            assert(self.keys@ =~= insert_at(pre.keys, i as int, key));
            lemma_room(pre, key, status);
            let first = Write::Insert { index: i as int, key };
            lemma_single_write(pre, first);
            if !status { lemma_push_write(pre, seq![first], Write::Split { count: self.split as nat }); }
        }
        Ghost(writes)
    }
    fn remove_at(&mut self, index: usize) -> (r: (Distance, Ghost<Seq<Write>>))
        requires wf(old(self).view()), index < old(self).keys.len(),
        ensures r.0 == old(self).keys@[index as int], self.view() == removed(old(self).view(), index as int),
            wf(self.view()), apply_writes(old(self).view(), r.1@) == self.view(),
            self.initial == old(self).initial, self.log == old(self).log,
    {
        let ghost pre = self.view();
        let key = self.keys.remove(index);
        let ghost writes = seq![Write::Remove { index: index as int }];
        let was_disconnected = index < self.split;
        if was_disconnected { self.split -= 1; }
        let ghost writes = if was_disconnected { writes.push(Write::Split { count: self.split as nat }) } else { writes };
        proof {
            assert(self.keys@ =~= erase(pre.keys, index as int)); lemma_remove(pre, index as int);
            let first = Write::Remove { index: index as int };
            lemma_single_write(pre, first);
            if was_disconnected { lemma_push_write(pre, seq![first], Write::Split { count: self.split as nat }); }
        }
        (key, Ghost(writes))
    }
    proof fn commit(&self, pre: State, writes: Seq<Write>, action: Action, outcome: Outcome) -> (log: Seq<Segment>)
        requires valid_log(self.initial@, self.log@), replay(self.initial@, self.log@) == pre,
            apply_writes(pre, writes) == self.view(), step(pre, self.view(), action, outcome),
        ensures wf(self.view()), valid_log(self.initial@, log), replay(self.initial@, log) == self.view(),
            log == self.log@.push(Segment { action, writes, outcome }),
            log.drop_last() == self.log@, log.len() == self.log@.len() + 1,
    {
        theorem_replay(self.initial@, self.log@);
        lemma_preserves(pre, action);
        let segment = Segment { action, writes, outcome };
        let log = self.log@.push(segment);
        assert(log.drop_last() =~= self.log@);
        log
    }
    pub fn insert(&mut self, key: Distance, status: bool, now: u64) -> (r: Outcome)
        requires old(self).inv(), absent(old(self).view(), key), now as int + old(self).timeout as int <= u64::MAX,
        ensures self.inv(), step(old(self).view(), self.view(), Action::Insert { key, connected: status, now }, r),
            self.initial == old(self).initial, self.log@.len() == old(self).log@.len() + 1,
            self.log@.drop_last() == old(self).log@,
    {
        let ghost pre = self.view();
        let ghost action = Action::Insert { key, connected: status, now };
        if self.keys.len() < self.capacity {
            let writes = self.room(key, status);
            proof { let log = self.commit(pre, writes@, action, Outcome::Inserted); self.log = Ghost(log); }
            Outcome::Inserted
        } else if status && self.split > 0 && self.pending.is_none() {
            let p = Pending { key, connected: true, deadline: now + self.timeout };
            self.pending = Some(p);
            let r = Outcome::Pending(self.keys[0]);
            proof { lemma_single_write(pre, Write::Pending { value: Some(p) }); let log = self.commit(pre, seq![Write::Pending { value: Some(p) }], action, r); self.log = Ghost(log); }
            r
        } else {
            proof { let log = self.commit(pre, Seq::empty(), action, Outcome::Full); self.log = Ghost(log); }
            Outcome::Full
        }
    }
    pub fn remove(&mut self, index: usize)
        requires old(self).inv(), index < old(self).keys.len(),
        ensures self.inv(), self.view() == removed(old(self).view(), index as int),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.view();
        let (_, writes) = self.remove_at(index);
        proof { let log = self.commit(pre, writes@, Action::Remove { index: index as int }, Outcome::Unchanged); self.log = Ghost(log); }
    }
    pub fn update(&mut self, index: usize, status: bool)
        requires old(self).inv(), index < old(self).keys.len(),
        ensures self.inv(), self.view() == updated(old(self).view(), index as int, status),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.view();
        let (key, first) = self.remove_at(index);
        let ghost mut writes = first@;
        if index == 0 && status {
            self.pending = None;
            let ghost w = Write::Pending { value: None };
            proof { lemma_push_write(pre, writes, w); }
            proof { writes = writes.push(w); }
        }
        let ghost mid = self.view();
        proof { lemma_erase_keys(pre.keys, index as int); }
        let second = self.room(key, status);
        proof {
            lemma_append(pre, writes, second@);
            let log = self.commit(pre, writes + second@, Action::Update { index: index as int, connected: status }, Outcome::Unchanged);
            self.log = Ghost(log);
        }
    }
    pub fn update_pending(&mut self, status: bool)
        requires old(self).inv(),
        ensures self.inv(), self.view() == transition(old(self).view(), Action::UpdatePending { connected: status }),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.view();
        let ghost mut writes = Seq::empty();
        if let Some(p) = self.pending {
            self.pending = Some(Pending { connected: status, ..p });
            proof { lemma_single_write(pre, Write::Pending { value: self.pending }); writes = seq![Write::Pending { value: self.pending }]; }
        }
        proof { let log = self.commit(pre, writes, Action::UpdatePending { connected: status }, Outcome::Unchanged); self.log = Ghost(log); }
    }
    pub fn remove_pending(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.view() == transition(old(self).view(), Action::RemovePending),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.view();
        self.pending = None;
        proof { lemma_single_write(pre, Write::Pending { value: None }); let log = self.commit(pre, seq![Write::Pending { value: None }], Action::RemovePending, Outcome::Unchanged); self.log = Ghost(log); }
    }
    /// Entry/iter/bucket/closest invoke this before observing the accessed bucket.
    /// Merely advancing `now`, or draining applied events, does not invoke it.
    pub fn access(&mut self, now: u64) -> (r: Outcome)
        requires old(self).inv(),
        ensures self.inv(), step(old(self).view(), self.view(), Action::Access { now }, r),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.view();
        let ghost action = Action::Access { now };
        if let Some(p) = self.pending {
            if now >= p.deadline {
                self.pending = None;
                let ghost mut writes = seq![Write::Pending { value: None }];
                proof { lemma_single_write(pre, Write::Pending { value: None }); }
                if self.keys.len() >= self.capacity && self.split == 0 {
                    proof { let log = self.commit(pre, writes, action, Outcome::Unchanged); self.log = Ghost(log); }
                    return Outcome::Unchanged;
                }
                let mut evicted = None;
                if self.keys.len() >= self.capacity {
                    let (key, more) = self.remove_at(0);
                    evicted = Some(key);
                    proof { lemma_append(pre, writes, more@); writes = writes + more@; }
                }
                proof {
                    if pre.keys.len() >= pre.capacity { lemma_erase_keys(pre.keys, 0); }
                }
                let more = self.room(p.key, p.connected);
                let r = Outcome::Applied(p.key, evicted);
                proof {
                    lemma_append(pre, writes, more@);
                    let log = self.commit(pre, writes + more@, action, r);
                    self.log = Ghost(log);
                }
                return r;
            }
        }
        proof { let log = self.commit(pre, Seq::empty(), action, Outcome::Unchanged); self.log = Ghost(log); }
        Outcome::Unchanged
    }
}

/// These are evidence categories, not a claim that every admitted peer serves.
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Admission { Manual, ConfirmedDialer, ConfirmedListener, Advertisement }
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Policy { OnConnected, Manual }
pub open spec fn admits(policy: Policy, source: Admission, connected: bool, address: bool) -> bool {
    source == Admission::Manual && address
    || policy == Policy::OnConnected && source == Admission::ConfirmedDialer && connected && address
}
pub fn admission(policy: Policy, source: Admission, connected: bool, address: bool) -> (r: bool)
    ensures r == admits(policy, source, connected, address),
{
    match source {
        Admission::Manual => address,
        Admission::ConfirmedDialer => matches!(policy, Policy::OnConnected) && connected && address,
        _ => false,
    }
}
/// Manual admission can be disconnected/unconfirmed; protocol confirmation is
/// not remote server-mode evidence. Existing-entry updates precede this policy.
pub proof fn theorem_admission_boundary(policy: Policy)
    ensures admits(policy, Admission::Manual, false, true),
        !admits(policy, Admission::Advertisement, true, true),
        !admits(policy, Admission::ConfirmedListener, true, true),
        !admits(Policy::Manual, Admission::ConfirmedDialer, true, true),
{}

impl Bucket {
    /// The AbsentEntry admission boundary. Existing resident/pending status and
    /// address updates are independent and must run before testing this gate.
    pub fn admit_absent(&mut self, key: Distance, status: bool, now: u64,
        policy: Policy, source: Admission, has_address: bool) -> (r: Option<Outcome>)
        requires old(self).inv(), absent(old(self).view(), key),
            now as int + old(self).timeout as int <= u64::MAX,
        ensures self.inv(),
            match r {
                Some(outcome) => admits(policy, source, status, has_address)
                    && step(old(self).view(), self.view(), Action::Insert { key, connected: status, now }, outcome),
                None => !admits(policy, source, status, has_address) && self.view() == old(self).view()
                    && self.log == old(self).log,
            },
    {
        if admission(policy, source, status, has_address) { Some(self.insert(key, status, now)) }
        else { None }
    }
    /// Geometry checked at the table's Entry boundary, including local-key
    /// rejection. This does not assume raw PeerIds are collision-free.
    pub fn insert_in_bucket(&mut self, local: Distance, index: usize, key: Distance, status: bool, now: u64)
        -> (r: Option<Outcome>)
        requires old(self).inv(), absent(old(self).view(), key), index < 256,
            now as int + old(self).timeout as int <= u64::MAX,
        ensures self.inv(),
            match r {
                Some(outcome) => geometry::in_bucket(geometry::xor(local, key), index as int)
                    && step(old(self).view(), self.view(), Action::Insert { key, connected: status, now }, outcome),
                None => !geometry::in_bucket(geometry::xor(local, key), index as int)
                    && self.view() == old(self).view() && self.log == old(self).log,
            },
    {
        let d = geometry::xor_distance(&local, &key);
        if let Some(actual) = geometry::bucket_index(&d) {
            if actual == index { return Some(self.insert(key, status, now)); }
            proof {
                if geometry::in_bucket(d, index as int) { geometry::theorem_partition(d, actual as int, index as int); }
            }
        } else {
            proof {
                geometry::lemma_zero_bit(d, index as int);
            }
        }
        None
    }
}

} // verus!
