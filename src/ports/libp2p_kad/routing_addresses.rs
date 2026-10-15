//! Exact-value Multiaddr abstraction. Host IDs must preserve and reflect
//! Multiaddr equality; qualification to authenticated peer identity is a host
//! boundary, not a property of Addresses. No six-address capacity is assumed.
//! Replace-to-existing uses the proposed deduplicating private correction;
//! routing_addresses_source.rs preserves the original duplicate witness.
use vstd::prelude::*;

verus! {
pub open spec fn distinct(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] != #[trigger] s[j]
}
pub open spec fn wf(s: Seq<u64>) -> bool { s.len() > 0 && distinct(s) }
pub open spec fn index(s: Seq<u64>, a: u64) -> int {
    choose|i: int| 0 <= i < s.len() && s[i] == a
}
pub open spec fn remove_at(s: Seq<u64>, i: int) -> Seq<u64> { s.take(i) + s.skip(i + 1) }
pub open spec fn replaced(s: Seq<u64>, old: u64, new: u64) -> Seq<u64> {
    if !s.contains(old) || old == new { s }
    else if s.contains(new) { remove_at(s, index(s, old)) }
    else { s.update(index(s, old), new) }
}
pub enum Action { Insert(u64), Remove(u64), Replace(u64, u64) }
pub enum Write { Push(u64), Remove(int), Set(int, u64) }
pub struct Segment { pub action: Action, pub writes: Seq<Write>, pub result: bool }
pub open spec fn next(s: Seq<u64>, a: Action) -> Seq<u64> {
    match a {
        Action::Insert(x) => if s.contains(x) { s } else { s.push(x) },
        Action::Remove(x) => if s.len() > 1 && s.contains(x) { remove_at(s, index(s, x)) } else { s },
        Action::Replace(a, b) => replaced(s, a, b),
    }
}
pub open spec fn result(s: Seq<u64>, a: Action) -> bool {
    match a {
        Action::Insert(x) => !s.contains(x),
        Action::Remove(x) => !(s.len() == 1 && s[0] == x),
        Action::Replace(a, _) => s.contains(a),
    }
}
pub open spec fn write(s: Seq<u64>, w: Write) -> Seq<u64> {
    match w { Write::Push(x) => s.push(x), Write::Remove(i) => remove_at(s, i), Write::Set(i, x) => s.update(i, x) }
}
pub open spec fn writes(s: Seq<u64>, log: Seq<Write>) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 { s } else { write(writes(s, log.drop_last()), log.last()) }
}
pub proof fn lemma_single(s: Seq<u64>, w: Write)
    ensures writes(s, seq![w]) == write(s, w),
{
    reveal_with_fuel(writes, 2);
    assert(seq![w].last() == w);
    assert(seq![w].drop_last() =~= Seq::<Write>::empty());
}
pub open spec fn replay(s: Seq<u64>, log: Seq<Segment>) -> Seq<u64>
    decreases log.len(),
{
    if log.len() == 0 { s } else { writes(replay(s, log.drop_last()), log.last().writes) }
}
pub open spec fn valid(s: Seq<u64>, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(s) } else {
        let pre = replay(s, log.drop_last());
        valid(s, log.drop_last()) && replay(s, log) == next(pre, log.last().action)
            && log.last().result == result(pre, log.last().action)
    }
}
pub proof fn lemma_index(s: Seq<u64>, a: u64, i: int)
    requires distinct(s), 0 <= i < s.len(), s[i] == a,
    ensures index(s, a) == i,
{
    let j = index(s, a);
    assert(exists|j: int| 0 <= j < s.len() && s[j] == a);
    if j < i { assert(s[j] != s[i]); }
    if i < j { assert(s[i] != s[j]); }
}
pub proof fn lemma_remove(s: Seq<u64>, i: int)
    requires distinct(s), 0 <= i < s.len(),
    ensures distinct(remove_at(s, i)), remove_at(s, i).len() + 1 == s.len(),
        forall|x: u64| #![auto] remove_at(s, i).contains(x) == (s.contains(x) && x != s[i]),
{
    let r = remove_at(s, i);
    assert forall|a: int, b: int| 0 <= a < b < r.len() implies #[trigger] r[a] != #[trigger] r[b] by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(r[a] == s[x] && r[b] == s[y]);
    }
    assert forall|x: u64| r.contains(x) == (s.contains(x) && x != s[i]) by {
        if r.contains(x) {
            let j = choose|j: int| 0 <= j < r.len() && r[j] == x;
            let k = if j < i { j } else { j + 1 };
            assert(r[j] == s[k]);
            if k < i { assert(s[k] != s[i]); } else { assert(s[i] != s[k]); }
        }
        if s.contains(x) && x != s[i] {
            let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
            assert(r[if j < i { j } else { j - 1 }] == x);
        }
    }
}
pub proof fn theorem_replace(s: Seq<u64>, old: u64, new: u64)
    requires wf(s),
    ensures wf(replaced(s, old, new)),
        forall|x: u64| #![auto] replaced(s, old, new).contains(x) ==
            if s.contains(old) { (s.contains(x) && x != old) || x == new } else { s.contains(x) },
{
    if s.contains(old) && old != new {
        let i = index(s, old);
        assert(exists|i: int| 0 <= i < s.len() && s[i] == old);
        if s.contains(new) {
            let j = choose|j: int| 0 <= j < s.len() && s[j] == new;
            assert(i != j);
            lemma_remove(s, i);
        } else {
            assert forall|a: int, b: int| 0 <= a < b < s.len() implies
                #[trigger] s.update(i, new)[a] != #[trigger] s.update(i, new)[b] by {
                if a == i || b == i { assert(!s.contains(new)); }
            }
            assert forall|x: u64| #![auto] s.update(i, new).contains(x) == ((s.contains(x) && x != old) || x == new) by {
                if s.update(i, new).contains(x) {
                    let j = choose|j: int| 0 <= j < s.len() && s.update(i, new)[j] == x;
                    if j != i { lemma_index(s, old, i); }
                }
                if s.contains(x) && x != old {
                    let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
                    assert(s.update(i, new)[j] == x);
                }
                if x == new { assert(s.update(i, new)[i] == x); }
            }
        }
    }
}
pub proof fn lemma_preserves(s: Seq<u64>, a: Action)
    requires wf(s),
    ensures wf(next(s, a)),
{
    match a {
        Action::Insert(x) => {
            if !s.contains(x) {
                assert forall|i: int, j: int| 0 <= i < j < s.push(x).len() implies
                    #[trigger] s.push(x)[i] != #[trigger] s.push(x)[j] by {
                    if j == s.len() { assert(s[i] != x); }
                }
            }
        },
        Action::Remove(x) => {
            if s.len() > 1 && s.contains(x) {
                assert(exists|i: int| 0 <= i < s.len() && s[i] == x);
                lemma_remove(s, index(s, x));
            }
        },
        Action::Replace(a, b) => theorem_replace(s, a, b),
    }
}
pub proof fn theorem_log(initial: Seq<u64>, log: Seq<Segment>)
    requires valid(initial, log),
    ensures wf(replay(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 { theorem_log(initial, log.drop_last()); lemma_preserves(replay(initial, log.drop_last()), log.last().action); }
}
pub struct Addresses { pub values: Vec<u64>, pub initial: Ghost<Seq<u64>>, pub log: Ghost<Seq<Segment>> }
impl Addresses {
    pub open spec fn inv(&self) -> bool { wf(self.values@) && valid(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.values@ }
    pub fn new(value: u64) -> (r: Self)
        ensures r.inv(), r.values@ == seq![value],
    {
        let mut values = Vec::new(); values.push(value);
        let ghost initial = seq![value];
        Addresses { values, initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }
    pub fn find(&self, value: u64) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r { Some(i) => i < self.values.len() && self.values@[i as int] == value && index(self.values@, value) == i,
            None => !self.values@.contains(value) },
    {
        let mut i = 0usize;
        while i < self.values.len()
            invariant i <= self.values.len(), self.inv(), forall|j: int| 0 <= j < i ==> self.values@[j] != value,
            decreases self.values.len() - i,
        {
            if self.values[i] == value { proof { lemma_index(self.values@, value, i as int); } return Some(i); }
            i += 1;
        }
        None
    }
    proof fn close(&self, pre: Seq<u64>, action: Action, log: Seq<Write>, output: bool) -> (next_log: Seq<Segment>)
        requires valid(self.initial@, self.log@), replay(self.initial@, self.log@) == pre,
            self.values@ == writes(pre, log), self.values@ == next(pre, action), output == result(pre, action),
        ensures wf(self.values@), valid(self.initial@, next_log), replay(self.initial@, next_log) == self.values@,
            next_log == self.log@.push(Segment { action, writes: log, result: output }),
            next_log.drop_last() == self.log@, next_log.len() == self.log@.len() + 1,
    {
        theorem_log(self.initial@, self.log@); lemma_preserves(pre, action);
        let next_log = self.log@.push(Segment { action, writes: log, result: output });
        assert(next_log.drop_last() =~= self.log@);
        next_log
    }
    pub fn insert(&mut self, value: u64) -> (r: bool)
        requires old(self).inv(),
        ensures self.inv(), self.values@ == next(old(self).values@, Action::Insert(value)), r == result(old(self).values@, Action::Insert(value)),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.values@;
        if self.find(value).is_some() {
            proof { let log = self.close(pre, Action::Insert(value), Seq::empty(), false); self.log = Ghost(log); } false
        } else {
            self.values.push(value);
            proof { lemma_single(pre, Write::Push(value)); let log = self.close(pre, Action::Insert(value), seq![Write::Push(value)], true); self.log = Ghost(log); } true
        }
    }
    /// False models Err(()) for removal of the final address.
    pub fn remove(&mut self, value: u64) -> (r: bool)
        requires old(self).inv(),
        ensures self.inv(), self.values@ == next(old(self).values@, Action::Remove(value)), r == result(old(self).values@, Action::Remove(value)),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.values@;
        if let Some(i) = self.find(value) {
            if self.values.len() == 1 {
                proof { let log = self.close(pre, Action::Remove(value), Seq::empty(), false); self.log = Ghost(log); } return false;
            }
            self.values.remove(i);
            proof { assert(self.values@ =~= remove_at(pre, i as int)); lemma_single(pre, Write::Remove(i as int)); let log = self.close(pre, Action::Remove(value), seq![Write::Remove(i as int)], true); self.log = Ghost(log); }
        } else { proof { let log = self.close(pre, Action::Remove(value), Seq::empty(), true); self.log = Ghost(log); } }
        true
    }
    pub fn replace(&mut self, from: u64, to: u64) -> (r: bool)
        requires old(self).inv(),
        ensures self.inv(), self.values@ == replaced(old(self).values@, from, to), r == old(self).values@.contains(from),
            self.log@.drop_last() == old(self).log@, self.log@.len() == old(self).log@.len() + 1,
    {
        let ghost pre = self.values@;
        if let Some(i) = self.find(from) {
            if from == to { proof { let log = self.close(pre, Action::Replace(from, to), Seq::empty(), true); self.log = Ghost(log); } }
            else if self.find(to).is_some() {
                self.values.remove(i);
                proof { assert(self.values@ =~= remove_at(pre, i as int)); lemma_single(pre, Write::Remove(i as int)); let log = self.close(pre, Action::Replace(from, to), seq![Write::Remove(i as int)], true); self.log = Ghost(log); }
            } else {
                self.values.set(i, to);
                proof { lemma_single(pre, Write::Set(i as int, to)); let log = self.close(pre, Action::Replace(from, to), seq![Write::Set(i as int, to)], true); self.log = Ghost(log); }
            }
            true
        } else { proof { let log = self.close(pre, Action::Replace(from, to), Seq::empty(), false); self.log = Ghost(log); } false }
    }
}
} // verus!
