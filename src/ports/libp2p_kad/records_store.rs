//! Bounded volatile record map. Source: record/store/memory.rs:109-209.
//! Vector order replaces unspecified HashMap iteration; keys remain full 256-bit
//! host-hashed identities. Values are actual byte vectors, not ranks or hashes.
//! Provider addresses are opaque lossless host-encoded address-list bytes; their
//! parsing/reachability is not a store obligation. No intrinsic expiry, version
//! validation, authorization, persistence, or nearest-provider admission exists.
use vstd::prelude::*;
use super::super::model::Distance;

verus! {

pub struct Record {
    pub key: Distance,
    pub value: Vec<u8>,
    pub publisher: Option<Distance>,
    pub expires: Option<u64>,
}
pub struct Value {
    pub key: Distance,
    pub value: Seq<u8>,
    pub publisher: Option<Distance>,
    pub expires: Option<u64>,
}
impl View for Record {
    type V = Value;
    open spec fn view(&self) -> Value {
        Value { key: self.key, value: self.value@, publisher: self.publisher, expires: self.expires }
    }
}
pub struct Provider {
    pub key: Distance,
    pub peer: Distance,
    pub addresses: Vec<u8>,
    pub expires: Option<u64>,
}
pub struct ProviderValue {
    pub key: Distance,
    pub peer: Distance,
    pub addresses: Seq<u8>,
    pub expires: Option<u64>,
}
impl View for Provider {
    type V = ProviderValue;
    open spec fn view(&self) -> ProviderValue {
        ProviderValue { key: self.key, peer: self.peer, addresses: self.addresses@, expires: self.expires }
    }
}
pub open spec fn values(rs: Seq<Record>) -> Seq<Value> {
    Seq::new(rs.len(), |i: int| rs[i]@)
}
pub open spec fn providers(rs: Seq<Provider>) -> Seq<ProviderValue> {
    Seq::new(rs.len(), |i: int| rs[i]@)
}
pub proof fn lemma_values_projection(rs: Seq<Record>)
    ensures forall|v: Value| values(rs).contains(v) <==>
        exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v,
{
    assert forall|v: Value| values(rs).contains(v) <==>
        (exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v) by {
        if values(rs).contains(v) {
            let i = choose|i: int| 0 <= i < values(rs).len() && values(rs)[i] == v;
            assert(rs[i]@ == v);
        }
        if exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v {
            let i = choose|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v;
            assert(values(rs)[i] == v);
            assert(values(rs).contains(v));
        }
    }
}
pub proof fn lemma_providers_projection(rs: Seq<Provider>)
    ensures forall|v: ProviderValue| providers(rs).contains(v) <==>
        exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v,
{
    assert forall|v: ProviderValue| providers(rs).contains(v) <==>
        (exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v) by {
        if providers(rs).contains(v) {
            let i = choose|i: int| 0 <= i < providers(rs).len() && providers(rs)[i] == v;
            assert(rs[i]@ == v);
        }
        if exists|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v {
            let i = choose|i: int| #![auto] 0 <= i < rs.len() && rs[i]@ == v;
            assert(providers(rs)[i] == v);
            assert(providers(rs).contains(v));
        }
    }
}
pub open spec fn record_unique(rs: Seq<Value>) -> bool {
    forall|i: int, j: int| #![auto] 0 <= i < j < rs.len() ==> rs[i].key != rs[j].key
}
pub open spec fn provider_unique(ps: Seq<ProviderValue>) -> bool {
    forall|i: int, j: int| #![auto] 0 <= i < j < ps.len() ==> ps[i].key != ps[j].key || ps[i].peer != ps[j].peer
}
pub open spec fn has_record(rs: Seq<Value>, key: Distance) -> bool {
    exists|i: int| #![auto] 0 <= i < rs.len() && rs[i].key == key
}
pub open spec fn has_provider(ps: Seq<ProviderValue>, key: Distance, peer: Distance) -> bool {
    exists|i: int| #![auto] 0 <= i < ps.len() && ps[i].key == key && ps[i].peer == peer
}
pub open spec fn key_count(ps: Seq<ProviderValue>, key: Distance) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 { 0 } else { key_count(ps.drop_last(), key) + if ps.last().key == key { 1nat } else { 0nat } }
}
pub open spec fn remove_at<A>(s: Seq<A>, i: int) -> Seq<A> {
    s.take(i) + s.skip(i + 1)
}
pub proof fn lemma_push_members<A>(s: Seq<A>, value: A)
    ensures forall|x: A| #![auto] s.push(value).contains(x) <==> s.contains(x) || x == value,
{
    assert forall|x: A| #![auto] s.push(value).contains(x) <==> s.contains(x) || x == value by {
        if s.push(value).contains(x) {
            let i = choose|i: int| 0 <= i < s.push(value).len() && s.push(value)[i] == x;
            if i < s.len() { assert(s[i] == x); assert(s.contains(x)); }
            else { assert(x == value); }
        }
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(s.push(value)[i] == x);
            assert(s.push(value).contains(x));
        } else if x == value {
            assert(s.push(value)[s.len() as int] == x);
            assert(s.push(value).contains(x));
        }
    }
}
pub proof fn lemma_update_members<A>(s: Seq<A>, i: int, value: A)
    requires 0 <= i < s.len(),
    ensures forall|x: A| s.update(i, value).contains(x) <==>
        x == value || exists|j: int| 0 <= j < s.len() && j != i && s[j] == x,
{
    assert forall|x: A| s.update(i, value).contains(x) <==>
        (x == value || exists|j: int| 0 <= j < s.len() && j != i && s[j] == x) by {
        if s.update(i, value).contains(x) {
            let j = choose|j: int| 0 <= j < s.len() && s.update(i, value)[j] == x;
            if j != i { assert(s[j] == x); } else { assert(x == value); }
        }
        if x == value {
            assert(s.update(i, value)[i] == x);
            assert(s.update(i, value).contains(x));
        } else if exists|j: int| 0 <= j < s.len() && j != i && s[j] == x {
            let j = choose|j: int| 0 <= j < s.len() && j != i && s[j] == x;
            assert(s.update(i, value)[j] == x);
            assert(s.update(i, value).contains(x));
        }
    }
}
pub proof fn lemma_remove_members<A>(s: Seq<A>, i: int)
    requires 0 <= i < s.len(),
    ensures forall|x: A| remove_at(s, i).contains(x) <==>
        exists|j: int| 0 <= j < s.len() && j != i && s[j] == x,
{
    assert forall|x: A| remove_at(s, i).contains(x) <==>
        (exists|j: int| 0 <= j < s.len() && j != i && s[j] == x) by {
        if remove_at(s, i).contains(x) {
            let j = choose|j: int| 0 <= j < remove_at(s, i).len() && remove_at(s, i)[j] == x;
            let k = if j < i { j } else { j + 1 };
            assert(0 <= k < s.len() && k != i && s[k] == x);
        }
        if exists|j: int| 0 <= j < s.len() && j != i && s[j] == x {
            let j = choose|j: int| 0 <= j < s.len() && j != i && s[j] == x;
            let k = if j < i { j } else { j - 1 };
            assert(0 <= k < remove_at(s, i).len() && remove_at(s, i)[k] == x);
            assert(remove_at(s, i).contains(x));
        }
    }
}
pub proof fn lemma_count_set(ps: Seq<ProviderValue>, i: int, value: ProviderValue)
    requires 0 <= i < ps.len(), value.key == ps[i].key,
    ensures forall|key: Distance| #![auto] key_count(ps.update(i, value), key) == key_count(ps, key),
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        assert(ps.update(i, value).drop_last() =~= ps.drop_last());
    } else {
        assert(ps.update(i, value).drop_last() =~= ps.drop_last().update(i, value));
        lemma_count_set(ps.drop_last(), i, value);
    }
    assert forall|key: Distance| #![auto] key_count(ps.update(i, value), key) == key_count(ps, key) by {
        reveal_with_fuel(key_count, 2);
        if i == ps.len() - 1 {
            assert(ps.update(i, value).last().key == ps.last().key);
        } else {
            assert(ps.update(i, value).last() == ps.last());
            assert(key_count(ps.drop_last().update(i, value), key) == key_count(ps.drop_last(), key));
        }
    }
}
pub proof fn lemma_count_remove(ps: Seq<ProviderValue>, i: int)
    requires 0 <= i < ps.len(),
    ensures forall|key: Distance| #![auto] key_count(remove_at(ps, i), key) as int
        == key_count(ps, key) as int - if ps[i].key == key { 1int } else { 0int },
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        assert(remove_at(ps, i) =~= ps.drop_last());
    } else {
        assert(remove_at(ps, i).drop_last() =~= remove_at(ps.drop_last(), i));
        assert(remove_at(ps, i).last() == ps.last());
        lemma_count_remove(ps.drop_last(), i);
    }
    assert forall|key: Distance| #![auto] key_count(remove_at(ps, i), key) as int
        == key_count(ps, key) as int - if ps[i].key == key { 1int } else { 0int } by {
        reveal_with_fuel(key_count, 2);
        if i == ps.len() - 1 {
            assert(ps.last() == ps[i]);
        } else {
            assert(key_count(remove_at(ps.drop_last(), i), key) as int
                == key_count(ps.drop_last(), key) as int - if ps[i].key == key { 1int } else { 0int });
        }
    }
}
pub proof fn lemma_count_absent(ps: Seq<ProviderValue>, key: Distance)
    requires forall|i: int| #![auto] 0 <= i < ps.len() ==> ps[i].key != key,
    ensures key_count(ps, key) == 0,
    decreases ps.len(),
{
    if ps.len() > 0 { lemma_count_absent(ps.drop_last(), key); }
}
pub proof fn lemma_count_zero(ps: Seq<ProviderValue>, key: Distance)
    ensures (key_count(ps, key) == 0) <==>
        (forall|i: int| #![auto] 0 <= i < ps.len() ==> ps[i].key != key),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_count_zero(ps.drop_last(), key);
        assert forall|i: int| #![auto] 0 <= i < ps.len() && key_count(ps, key) == 0
            implies ps[i].key != key by {
            if i < ps.len() - 1 { assert(ps.drop_last()[i] == ps[i]); }
            else { assert(ps[i] == ps.last()); }
        }
    }
}

pub struct State {
    pub local: Distance,
    pub records: Seq<Value>,
    pub providers: Seq<ProviderValue>,
    // This is the executable providers HashMap's domain, including empty lists
    // at max_providers_per_key=0, not the misleadingly named local-only limit.
    pub provider_keys: Seq<Distance>,
    // The local index stores complete ProviderValues, like upstream HashSet.
    pub provided: Seq<ProviderValue>,
    pub max_records: nat,
    pub max_value_bytes: nat,
    pub max_provider_keys: nat,
    pub max_per_key: nat,
}
pub open spec fn wf(s: State) -> bool {
    &&& record_unique(s.records)
    &&& s.records.len() <= s.max_records
    &&& forall|i: int| #![auto] 0 <= i < s.records.len() ==> s.records[i].value.len() < s.max_value_bytes
    &&& provider_unique(s.providers)
    &&& s.provider_keys.no_duplicates()
    &&& s.provider_keys.len() <= s.max_provider_keys
    &&& forall|i: int| #![auto] 0 <= i < s.providers.len() ==>
        s.provider_keys.contains(s.providers[i].key) && key_count(s.providers, s.providers[i].key) <= s.max_per_key
    &&& provider_unique(s.provided)
    &&& forall|p: ProviderValue| #![auto] s.provided.contains(p) <==> s.providers.contains(p) && p.peer == s.local
}

pub proof fn lemma_record_index(rs: Seq<Value>, i: int)
    requires record_unique(rs), 0 <= i < rs.len(),
    ensures rs.contains(rs[i]),
        forall|r: Value| rs.contains(r) && r.key == rs[i].key ==> r == rs[i],
{
    assert(rs.contains(rs[i]));
    assert forall|r: Value| rs.contains(r) && r.key == rs[i].key implies r == rs[i] by {
        let j = choose|j: int| 0 <= j < rs.len() && rs[j] == r;
        if j < i { assert(rs[j].key != rs[i].key); }
        if i < j { assert(rs[i].key != rs[j].key); }
    }
}
pub proof fn lemma_provider_index(ps: Seq<ProviderValue>, i: int)
    requires provider_unique(ps), 0 <= i < ps.len(),
    ensures ps.contains(ps[i]),
        forall|p: ProviderValue| ps.contains(p) && p.key == ps[i].key && p.peer == ps[i].peer ==> p == ps[i],
{
    assert(ps.contains(ps[i]));
    assert forall|p: ProviderValue| ps.contains(p) && p.key == ps[i].key && p.peer == ps[i].peer implies p == ps[i] by {
        let j = choose|j: int| 0 <= j < ps.len() && ps[j] == p;
        if j < i { assert(ps[j].key != ps[i].key || ps[j].peer != ps[i].peer); }
        if i < j { assert(ps[i].key != ps[j].key || ps[i].peer != ps[j].peer); }
    }
}
pub proof fn lemma_record_without(rs: Seq<Value>, i: int)
    requires record_unique(rs), 0 <= i < rs.len(),
    ensures forall|r: Value| (exists|j: int| 0 <= j < rs.len() && j != i && rs[j] == r)
        <==> rs.contains(r) && r.key != rs[i].key,
{
    assert forall|r: Value| (exists|j: int| 0 <= j < rs.len() && j != i && rs[j] == r)
        <==> rs.contains(r) && r.key != rs[i].key by {
        if exists|j: int| 0 <= j < rs.len() && j != i && rs[j] == r {
            let j = choose|j: int| 0 <= j < rs.len() && j != i && rs[j] == r;
            assert(rs.contains(r));
            if j < i { assert(rs[j].key != rs[i].key); }
            else { assert(rs[i].key != rs[j].key); }
        }
        if rs.contains(r) && r.key != rs[i].key {
            let j = choose|j: int| 0 <= j < rs.len() && rs[j] == r;
            assert(j != i);
        }
    }
}
pub proof fn lemma_provider_without(ps: Seq<ProviderValue>, i: int)
    requires provider_unique(ps), 0 <= i < ps.len(),
    ensures forall|p: ProviderValue| (exists|j: int| 0 <= j < ps.len() && j != i && ps[j] == p)
        <==> ps.contains(p) && (p.key != ps[i].key || p.peer != ps[i].peer),
{
    assert forall|p: ProviderValue| (exists|j: int| 0 <= j < ps.len() && j != i && ps[j] == p)
        <==> ps.contains(p) && (p.key != ps[i].key || p.peer != ps[i].peer) by {
        if exists|j: int| 0 <= j < ps.len() && j != i && ps[j] == p {
            let j = choose|j: int| 0 <= j < ps.len() && j != i && ps[j] == p;
            assert(ps.contains(p));
            if j < i { assert(ps[j].key != ps[i].key || ps[j].peer != ps[i].peer); }
            else { assert(ps[i].key != ps[j].key || ps[i].peer != ps[j].peer); }
        }
        if ps.contains(p) && (p.key != ps[i].key || p.peer != ps[i].peer) {
            let j = choose|j: int| 0 <= j < ps.len() && ps[j] == p;
            assert(j != i);
        }
    }
}
pub proof fn lemma_provider_set_unique(ps: Seq<ProviderValue>, i: int, value: ProviderValue)
    requires provider_unique(ps), 0 <= i < ps.len(),
        value.key == ps[i].key, value.peer == ps[i].peer,
    ensures provider_unique(ps.update(i, value)),
{
    assert forall|a: int, b: int| #![auto] 0 <= a < b < ps.update(i, value).len() implies
        ps.update(i, value)[a].key != ps.update(i, value)[b].key
            || ps.update(i, value)[a].peer != ps.update(i, value)[b].peer by {
        assert(ps.update(i, value)[a].key == ps[a].key);
        assert(ps.update(i, value)[b].key == ps[b].key);
        assert(ps.update(i, value)[a].peer == ps[a].peer);
        assert(ps.update(i, value)[b].peer == ps[b].peer);
    }
}
pub proof fn lemma_provider_push_unique(ps: Seq<ProviderValue>, value: ProviderValue)
    requires provider_unique(ps), !has_provider(ps, value.key, value.peer),
    ensures provider_unique(ps.push(value)),
{
    assert forall|a: int, b: int| #![auto] 0 <= a < b < ps.push(value).len() implies
        ps.push(value)[a].key != ps.push(value)[b].key
            || ps.push(value)[a].peer != ps.push(value)[b].peer by {
        if b == ps.len() {
            assert(ps[a].key != value.key || ps[a].peer != value.peer);
        }
    }
}
pub proof fn lemma_provider_remove_unique(ps: Seq<ProviderValue>, i: int)
    requires provider_unique(ps), 0 <= i < ps.len(),
    ensures provider_unique(remove_at(ps, i)),
{
    assert forall|a: int, b: int| #![auto] 0 <= a < b < remove_at(ps, i).len() implies
        remove_at(ps, i)[a].key != remove_at(ps, i)[b].key
            || remove_at(ps, i)[a].peer != remove_at(ps, i)[b].peer by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(0 <= x < y < ps.len());
        assert(remove_at(ps, i)[a] == ps[x]);
        assert(remove_at(ps, i)[b] == ps[y]);
    }
}
pub proof fn lemma_remove_unique<A>(s: Seq<A>, i: int)
    requires s.no_duplicates(), 0 <= i < s.len(),
    ensures remove_at(s, i).no_duplicates(),
{
    assert forall|a: int, b: int| 0 <= a < b < remove_at(s, i).len()
        implies remove_at(s, i)[a] != remove_at(s, i)[b] by {
        let x = if a < i { a } else { a + 1 };
        let y = if b < i { b } else { b + 1 };
        assert(0 <= x < y < s.len());
        assert(remove_at(s, i)[a] == s[x]);
        assert(remove_at(s, i)[b] == s[y]);
    }
}
pub proof fn lemma_record_members(rs: Seq<Value>, key: Distance)
    ensures has_record(rs, key) <==> exists|r: Value| #![auto] rs.contains(r) && r.key == key,
{
    if has_record(rs, key) {
        let i = choose|i: int| #![auto] 0 <= i < rs.len() && rs[i].key == key;
        assert(rs.contains(rs[i]));
    }
    if exists|r: Value| #![auto] rs.contains(r) && r.key == key {
        let r = choose|r: Value| #![auto] rs.contains(r) && r.key == key;
        let i = choose|i: int| 0 <= i < rs.len() && rs[i] == r;
        assert(rs[i].key == key);
    }
}
pub proof fn lemma_provider_members(ps: Seq<ProviderValue>, key: Distance, peer: Distance)
    ensures has_provider(ps, key, peer) <==>
        exists|p: ProviderValue| #![auto] ps.contains(p) && p.key == key && p.peer == peer,
{
    if has_provider(ps, key, peer) {
        let i = choose|i: int| #![auto] 0 <= i < ps.len() && ps[i].key == key && ps[i].peer == peer;
        assert(ps.contains(ps[i]));
    }
    if exists|p: ProviderValue| #![auto] ps.contains(p) && p.key == key && p.peer == peer {
        let p = choose|p: ProviderValue| #![auto] ps.contains(p) && p.key == key && p.peer == peer;
        let i = choose|i: int| 0 <= i < ps.len() && ps[i] == p;
        assert(ps[i].key == key && ps[i].peer == peer);
    }
}
pub proof fn lemma_provided_link(s: State, key: Distance)
    requires wf(s),
    ensures has_provider(s.providers, key, s.local) == has_provider(s.provided, key, s.local),
{
    lemma_provider_members(s.providers, key, s.local);
    lemma_provider_members(s.provided, key, s.local);
    if has_provider(s.providers, key, s.local) {
        let p = choose|p: ProviderValue| #![auto] s.providers.contains(p) && p.key == key && p.peer == s.local;
        assert(s.provided.contains(p));
    }
    if has_provider(s.provided, key, s.local) {
        let p = choose|p: ProviderValue| #![auto] s.provided.contains(p) && p.key == key && p.peer == s.local;
        assert(s.providers.contains(p));
    }
}
pub proof fn lemma_count_bound(s: State, key: Distance)
    requires wf(s),
    ensures key_count(s.providers, key) <= s.max_per_key,
{
    if exists|i: int| #![auto] 0 <= i < s.providers.len() && s.providers[i].key == key {
        let i = choose|i: int| #![auto] 0 <= i < s.providers.len() && s.providers[i].key == key;
        assert(key_count(s.providers, s.providers[i].key) <= s.max_per_key);
    } else {
        lemma_count_absent(s.providers, key);
    }
}

pub enum Write {
    RecordInsert { value: Value }, RecordSet { index: int, value: Value }, RecordRemove { index: int },
    ProviderKey { key: Distance }, ProviderKeyRemove { index: int },
    ProviderInsert { value: ProviderValue }, ProviderSet { index: int, value: ProviderValue }, ProviderRemove { index: int },
    ProvidedInsert { value: ProviderValue }, ProvidedSet { index: int, value: ProviderValue }, ProvidedRemove { index: int },
}
pub enum Action {
    Put { value: Value }, Remove { key: Distance },
    ProviderIgnored { key: Distance },
    ProviderPut { value: ProviderValue }, ProviderRemove { key: Distance, peer: Distance },
}
pub struct Segment { pub writes: Seq<Write>, pub action: Action }
pub open spec fn apply(s: State, w: Write) -> State {
    match w {
        Write::RecordInsert { value } => State { records: s.records.push(value), ..s },
        Write::RecordSet { index, value } => State { records: s.records.update(index, value), ..s },
        Write::RecordRemove { index } => State { records: remove_at(s.records, index), ..s },
        Write::ProviderKey { key } => State { provider_keys: s.provider_keys.push(key), ..s },
        Write::ProviderKeyRemove { index } => State { provider_keys: remove_at(s.provider_keys, index), ..s },
        Write::ProviderInsert { value } => State { providers: s.providers.push(value), ..s },
        Write::ProviderSet { index, value } => State { providers: s.providers.update(index, value), ..s },
        Write::ProviderRemove { index } => State { providers: remove_at(s.providers, index), ..s },
        Write::ProvidedInsert { value } => State { provided: s.provided.push(value), ..s },
        Write::ProvidedSet { index, value } => State { provided: s.provided.update(index, value), ..s },
        Write::ProvidedRemove { index } => State { provided: remove_at(s.provided, index), ..s },
    }
}
pub open spec fn writes(s: State, ws: Seq<Write>) -> State
    decreases ws.len(),
{ if ws.len() == 0 { s } else { apply(writes(s, ws.drop_last()), ws.last()) } }
pub open spec fn same_limits(a: State, b: State) -> bool {
    a.local == b.local && a.max_records == b.max_records && a.max_value_bytes == b.max_value_bytes
        && a.max_provider_keys == b.max_provider_keys && a.max_per_key == b.max_per_key
}
pub open spec fn step(pre: State, post: State, a: Action) -> bool {
    &&& same_limits(pre, post)
    &&& match a {
        Action::Put { value } => {
            &&& value.value.len() < pre.max_value_bytes
            &&& post.providers == pre.providers && post.provided == pre.provided && post.provider_keys == pre.provider_keys
            &&& post.records.contains(value)
            &&& forall|r: Value| #![auto] post.records.contains(r) <==> r == value || pre.records.contains(r) && r.key != value.key
        },
        Action::Remove { key } => {
            &&& post.providers == pre.providers && post.provided == pre.provided && post.provider_keys == pre.provider_keys
            &&& forall|r: Value| #![auto] post.records.contains(r) <==> pre.records.contains(r) && r.key != key
        },
        Action::ProviderPut { value } => {
            &&& post.records == pre.records
            &&& post.providers.contains(value)
            &&& forall|p: ProviderValue| #![auto] post.providers.contains(p) <==>
                p == value || pre.providers.contains(p) && (p.key != value.key || p.peer != value.peer)
        },
        Action::ProviderIgnored { key } => post.records == pre.records
            && post.providers == pre.providers && post.provided == pre.provided
            && post.provider_keys.contains(key),
        Action::ProviderRemove { key, peer } => {
            &&& post.records == pre.records
            &&& forall|p: ProviderValue| #![auto] post.providers.contains(p) <==>
                pre.providers.contains(p) && (p.key != key || p.peer != peer)
        },
    }
}

pub open spec fn provider_domain_extends(pre: State, post: State, key: Distance) -> bool {
    post.provider_keys.no_duplicates()
        && post.provider_keys.len() <= pre.max_provider_keys
        && post.provider_keys.contains(key)
        && forall|k: Distance| pre.provider_keys.contains(k) ==> post.provider_keys.contains(k)
}

pub proof fn lemma_provider_set_transition(pre: State, post: State, i: int,
    value: ProviderValue, local_index: Option<usize>)
    requires wf(pre), same_limits(pre, post), provider_domain_extends(pre, post, value.key),
        post.records == pre.records,
        0 <= i < pre.providers.len(), value.key == pre.providers[i].key,
        value.peer == pre.providers[i].peer,
        post.providers == pre.providers.update(i, value),
        if value.peer == pre.local {
            match local_index {
                Some(j) => j < pre.provided.len() && pre.provided[j as int].key == value.key
                    && post.provided == pre.provided.update(j as int, value),
                None => false,
            }
        } else { post.provided == pre.provided },
    ensures wf(post), step(pre, post, Action::ProviderPut { value }),
{
    if value.peer == pre.local {
        let j = local_index.unwrap() as int;
        assert(pre.provided.contains(pre.provided[j]));
        assert(pre.provided[j].peer == pre.local);
        lemma_provider_index(pre.providers, i);
        assert(pre.provided[j] == pre.providers[i]);
        lemma_update_members(pre.provided, j, value);
        lemma_provider_without(pre.provided, j);
        lemma_provider_set_unique(pre.provided, j, value);
    }
    lemma_update_members(pre.providers, i, value);
    lemma_provider_without(pre.providers, i);
    lemma_provider_set_unique(pre.providers, i, value);
    lemma_count_set(pre.providers, i, value);
    assert forall|j: int| #![auto] 0 <= j < post.providers.len() implies
        post.provider_keys.contains(post.providers[j].key)
            && key_count(post.providers, post.providers[j].key) <= post.max_per_key by {
        let key = post.providers[j].key;
        assert(key == pre.providers[j].key);
        assert(pre.provider_keys.contains(key));
        assert(key_count(post.providers, key) == key_count(pre.providers, key));
    }
    assert forall|p: ProviderValue| #![auto] post.provided.contains(p) <==>
        (post.providers.contains(p) && p.peer == post.local) by {
        assert(pre.provided.contains(p) == (pre.providers.contains(p) && p.peer == pre.local));
    }
}

pub proof fn lemma_provider_append_transition(pre: State, post: State, value: ProviderValue)
    requires wf(pre), same_limits(pre, post), provider_domain_extends(pre, post, value.key),
        post.records == pre.records, !has_provider(pre.providers, value.key, value.peer),
        key_count(pre.providers, value.key) < pre.max_per_key,
        post.providers == pre.providers.push(value),
        post.provided == if value.peer == pre.local { pre.provided.push(value) } else { pre.provided },
    ensures wf(post), step(pre, post, Action::ProviderPut { value }),
{
    if value.peer == pre.local {
        lemma_provided_link(pre, value.key);
        lemma_push_members(pre.provided, value);
        lemma_provider_push_unique(pre.provided, value);
    }
    lemma_push_members(pre.providers, value);
    lemma_provider_members(pre.providers, value.key, value.peer);
    lemma_provider_push_unique(pre.providers, value);
    assert(post.providers[pre.providers.len() as int] == value);
    assert(post.providers.contains(value));
    assert forall|p: ProviderValue| #![auto] pre.providers.contains(p) implies
        p.key != value.key || p.peer != value.peer by {
        let j = choose|j: int| 0 <= j < pre.providers.len() && pre.providers[j] == p;
        assert(pre.providers[j].key != value.key || pre.providers[j].peer != value.peer);
    }
    assert forall|p: ProviderValue| #![auto] post.providers.contains(p) <==>
        (p == value || pre.providers.contains(p) && (p.key != value.key || p.peer != value.peer)) by {}
    assert(post.providers.drop_last() =~= pre.providers);
    assert forall|j: int| #![auto] 0 <= j < post.providers.len() implies
        post.provider_keys.contains(post.providers[j].key)
            && key_count(post.providers, post.providers[j].key) <= post.max_per_key by {
        let key = post.providers[j].key;
        if key == value.key {
            assert(key_count(pre.providers, key) < pre.max_per_key);
        } else {
            assert(j < pre.providers.len());
            assert(key == pre.providers[j].key);
            assert(pre.provider_keys.contains(key));
        }
    }
    assert forall|p: ProviderValue| #![auto] post.provided.contains(p) <==>
        (post.providers.contains(p) && p.peer == post.local) by {
        assert(pre.provided.contains(p) == (pre.providers.contains(p) && p.peer == pre.local));
    }
}

pub proof fn lemma_provider_ignore_transition(pre: State, post: State, key: Distance)
    requires wf(pre), same_limits(pre, post), provider_domain_extends(pre, post, key),
        post.records == pre.records, post.providers == pre.providers, post.provided == pre.provided,
    ensures wf(post), step(pre, post, Action::ProviderIgnored { key }),
{
    assert forall|j: int| #![auto] 0 <= j < post.providers.len() implies
        post.provider_keys.contains(post.providers[j].key)
            && key_count(post.providers, post.providers[j].key) <= post.max_per_key by {
        assert(pre.provider_keys.contains(pre.providers[j].key));
    }
}
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{ if log.len() == 0 { initial } else { writes(replay(initial, log.drop_last()), log.last().writes) } }
pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) } else {
        log_wf(initial, log.drop_last()) && wf(replay(initial, log))
            && step(replay(initial, log.drop_last()), replay(initial, log), log.last().action)
    }
}
pub proof fn prefix(initial: State, log: Seq<Segment>, n: int)
    requires log_wf(initial, log), 0 <= n <= log.len(),
    ensures log_wf(initial, log.take(n)),
    decreases log.len(),
{
    if n == log.len() { assert(log.take(n) =~= log); }
    else { assert(log.drop_last().take(n) =~= log.take(n)); prefix(initial, log.drop_last(), n); }
}
pub proof fn theorem_log_refines(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures forall|i: int| 0 <= i <= log.len() ==> wf(replay(initial, #[trigger] log.take(i))),
        forall|i: int| 0 <= i < log.len() ==> step(replay(initial, log.take(i)),
            replay(initial, log.take(i + 1)), #[trigger] log[i].action),
{
    assert forall|i: int| 0 <= i <= log.len() implies wf(replay(initial, #[trigger] log.take(i))) by { prefix(initial, log, i); }
    assert forall|i: int| 0 <= i < log.len() implies step(replay(initial, log.take(i)),
        replay(initial, log.take(i + 1)), #[trigger] log[i].action) by {
        prefix(initial, log, i + 1);
        assert(log.take(i + 1).drop_last() =~= log.take(i));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error { ValueTooLarge, MaxRecords, MaxProvidedKeys, MaxProvidersPerKey }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProviderAdmission { Stored, Ignored }

pub struct Store {
    pub local: Distance,
    pub records: Vec<Record>,
    pub providers: Vec<Provider>,
    pub provider_keys: Vec<Distance>,
    pub provided: Vec<Provider>,
    pub max_records: usize,
    pub max_value_bytes: usize,
    pub max_provider_keys: usize,
    pub max_per_key: usize,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}

pub fn copy_bytes(input: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == input@,
{
    let mut out = Vec::with_capacity(input.len());
    let mut i = 0;
    while i < input.len()
        invariant i <= input.len(), out@ == input@.take(i as int),
        decreases input.len() - i,
    {
        out.push(input[i]);
        i += 1;
        proof { assert(out@ =~= input@.take(i as int)); }
    }
    proof { assert(input@.take(input.len() as int) =~= input@); }
    out
}
impl Record {
    pub fn copy(&self) -> (r: Record)
        ensures r@ == self@,
    { Record { key: self.key, value: copy_bytes(&self.value), publisher: self.publisher, expires: self.expires } }
}
impl Provider {
    pub fn copy(&self) -> (p: Provider)
        ensures p@ == self@,
    { Provider { key: self.key, peer: self.peer, addresses: copy_bytes(&self.addresses), expires: self.expires } }
}

impl Store {
    pub open spec fn state(self) -> State {
        State { local: self.local, records: values(self.records@), providers: providers(self.providers@),
            provider_keys: self.provider_keys@, provided: providers(self.provided@),
            max_records: self.max_records as nat, max_value_bytes: self.max_value_bytes as nat,
            max_provider_keys: self.max_provider_keys as nat, max_per_key: self.max_per_key as nat }
    }
    pub open spec fn inv(self) -> bool {
        wf(self.state()) && log_wf(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.state()
    }
    pub fn new(local: Distance, max_records: usize, max_value_bytes: usize, max_provider_keys: usize, max_per_key: usize) -> (s: Self)
        ensures s.inv(), s.local == local, s.max_records == max_records, s.max_value_bytes == max_value_bytes,
            s.max_provider_keys == max_provider_keys, s.max_per_key == max_per_key,
            s.records@.len() == 0, s.providers@.len() == 0, s.provided@.len() == 0, s.provider_keys@.len() == 0, s.log@.len() == 0,
    {
        let ghost initial = State { local, records: Seq::empty(), providers: Seq::empty(),
            provider_keys: Seq::empty(), provided: Seq::empty(), max_records: max_records as nat,
            max_value_bytes: max_value_bytes as nat, max_provider_keys: max_provider_keys as nat, max_per_key: max_per_key as nat };
        proof {
            assert(values(Seq::<Record>::empty()) =~= Seq::<Value>::empty());
            assert(providers(Seq::<Provider>::empty()) =~= Seq::<ProviderValue>::empty());
            assert(wf(initial));
        }
        Self { local, records: Vec::new(), providers: Vec::new(), provided: Vec::new(), provider_keys: Vec::new(),
            max_records, max_value_bytes, max_provider_keys, max_per_key,
            initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }
    proof fn close(&self, pre: State, ws: Seq<Write>, action: Action) -> (log: Seq<Segment>)
        requires log_wf(self.initial@, self.log@), replay(self.initial@, self.log@) == pre,
            self.state() == writes(pre, ws), step(pre, self.state(), action), wf(self.state()),
        ensures wf(self.state()), log_wf(self.initial@, log),
            replay(self.initial@, log) == self.state(),
            log == self.log@.push(Segment { writes: ws, action }),
    {
        let ghost log = self.log@.push(Segment { writes: ws, action });
        assert(log.drop_last() =~= self.log@);
        log
    }
    pub fn find_record(&self, key: Distance) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.records.len() && self.records@[i as int].key == key,
            None => !has_record(values(self.records@), key) },
    {
        let mut i = 0;
        while i < self.records.len()
            invariant i <= self.records.len(), forall|j: int| #![auto] 0 <= j < i ==> self.records@[j].key != key,
            decreases self.records.len() - i,
        {
            if self.records[i].key.equal(&key) { return Some(i); }
            i += 1;
        }
        None
    }
    pub fn put(&mut self, record: Record) -> (result: Result<(), Error>)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            same_limits(old(self).state(), self.state()),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            match result {
                Ok(()) => self.state().records.contains(record@)
                    && step(old(self).state(), self.state(), Action::Put { value: record@ }),
                Err(Error::ValueTooLarge) => record.value@.len() >= self.max_value_bytes && self.state() == old(self).state(),
                Err(Error::MaxRecords) => record.value@.len() < self.max_value_bytes && self.records.len() == self.max_records
                    && !has_record(values(self.records@), record.key) && self.state() == old(self).state(),
                _ => false,
            },
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        if record.value.len() >= self.max_value_bytes { return Err(Error::ValueTooLarge); }
        let ghost pre = self.state();
        let ghost value = record@;
        match self.find_record(record.key) {
            Some(i) => {
                self.records.set(i, record);
                proof {
                    assert(values(self.records@) =~= pre.records.update(i as int, value));
                    lemma_update_members(pre.records, i as int, value);
                    lemma_record_without(pre.records, i as int);
                    reveal_with_fuel(writes, 8);
                    let log = self.close(pre, seq![Write::RecordSet { index: i as int, value }], Action::Put { value });
                    self.log = Ghost(log);
                }
            },
            None => {
                if self.records.len() >= self.max_records { return Err(Error::MaxRecords); }
                self.records.push(record);
                proof {
                    assert(values(self.records@) =~= pre.records.push(value));
                    lemma_push_members(pre.records, value);
                    lemma_record_members(pre.records, value.key);
                    assert(self.state().records[pre.records.len() as int] == value);
                    assert(self.state().records.contains(value));
                    assert forall|r: Value| #![auto] pre.records.contains(r) implies r.key != value.key by {
                        let j = choose|j: int| 0 <= j < pre.records.len() && pre.records[j] == r;
                        assert(pre.records[j].key != value.key);
                    }
                    assert forall|r: Value| #![auto] self.state().records.contains(r) <==>
                        (r == value || pre.records.contains(r) && r.key != value.key) by {}
                    reveal_with_fuel(writes, 8);
                    let log = self.close(pre, seq![Write::RecordInsert { value }], Action::Put { value });
                    self.log = Ghost(log);
                }
            },
        }
        proof { assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@); }
        Ok(())
    }
    pub fn remove(&mut self, key: Distance)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            same_limits(old(self).state(), self.state()),
            !has_record(values(self.records@), key),
            step(old(self).state(), self.state(), Action::Remove { key }),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
    {
        let ghost pre = self.state();
        let ghost ws = Seq::<Write>::empty();
        if let Some(i) = self.find_record(key) {
            self.records.remove(i);
            proof {
                assert(values(self.records@) =~= remove_at(pre.records, i as int));
                lemma_remove_members(pre.records, i as int);
                lemma_record_without(pre.records, i as int);
                ws = seq![Write::RecordRemove { index: i as int }];
            }
        }
        proof {
            lemma_record_members(pre.records, key);
            reveal_with_fuel(writes, 8);
            let log = self.close(pre, ws, Action::Remove { key });
            lemma_record_members(self.state().records, key);
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }
    pub fn find_provider(&self, key: Distance, peer: Distance) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.providers.len() && self.providers@[i as int].key == key && self.providers@[i as int].peer == peer,
            None => !has_provider(providers(self.providers@), key, peer) },
    {
        let mut i = 0;
        while i < self.providers.len()
            invariant i <= self.providers.len(), forall|j: int| #![auto] 0 <= j < i ==> self.providers@[j].key != key || self.providers@[j].peer != peer,
            decreases self.providers.len() - i,
        {
            if self.providers[i].key.equal(&key) && self.providers[i].peer.equal(&peer) { return Some(i); }
            i += 1;
        }
        None
    }
    fn find_provided(&self, key: Distance) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r { Some(i) => i < self.provided.len() && self.provided@[i as int].key == key,
            None => !has_provider(providers(self.provided@), key, self.local) },
    {
        let mut i = 0;
        while i < self.provided.len()
            invariant i <= self.provided.len(), forall|j: int| #![auto] 0 <= j < i ==> self.provided@[j].key != key,
            decreases self.provided.len() - i,
        {
            if self.provided[i].key.equal(&key) { return Some(i); }
            i += 1;
        }
        None
    }
    fn find_key(&self, key: Distance) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.provider_keys.len() && self.provider_keys@[i as int] == key,
            None => !self.provider_keys@.contains(key) },
    {
        let mut i = 0;
        while i < self.provider_keys.len()
            invariant i <= self.provider_keys.len(), forall|j: int| 0 <= j < i ==> self.provider_keys@[j] != key,
            decreases self.provider_keys.len() - i,
        {
            if self.provider_keys[i].equal(&key) { return Some(i); }
            i += 1;
        }
        None
    }
    pub fn count_providers(&self, key: Distance) -> (count: usize)
        ensures count as nat == key_count(providers(self.providers@), key), count <= self.providers.len(),
    {
        let mut i = 0;
        let mut count = 0;
        while i < self.providers.len()
            invariant i <= self.providers.len(), count <= i,
                count as nat == key_count(providers(self.providers@).take(i as int), key),
            decreases self.providers.len() - i,
        {
            if self.providers[i].key.equal(&key) { count += 1; }
            proof { assert(providers(self.providers@).take(i as int + 1).drop_last() =~= providers(self.providers@).take(i as int)); }
            i += 1;
        }
        proof { assert(providers(self.providers@).take(i as int) =~= providers(self.providers@)); }
        count
    }
    /// Corrected local capacity failure; remote saturation retains the upstream
    /// documented successful-but-ignored result. Existing entries still update.
    #[verifier::spinoff_prover] // a separate solver: the proof is near the limit in the module's shared one
    pub fn add_provider(&mut self, provider: Provider) -> (result: Result<ProviderAdmission, Error>)
        requires old(self).inv(), old(self).providers.len() < usize::MAX, old(self).provided.len() < usize::MAX,
        ensures self.inv(), self.initial == old(self).initial,
            same_limits(old(self).state(), self.state()),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            match result {
                Ok(ProviderAdmission::Stored) => self.state().providers.contains(provider@)
                    && (provider.peer == self.local ==> self.state().provided.contains(provider@))
                    && step(old(self).state(), self.state(), Action::ProviderPut { value: provider@ }),
                Ok(ProviderAdmission::Ignored) => self.state().providers == old(self).state().providers
                    && self.state().provided == old(self).state().provided
                    && key_count(self.state().providers, provider.key) == self.max_per_key
                    && provider.peer != self.local,
                Err(Error::MaxProvidedKeys) => self.state() == old(self).state()
                    && !self.provider_keys@.contains(provider.key)
                    && self.provider_keys.len() == self.max_provider_keys,
                Err(Error::MaxProvidersPerKey) => self.state() == old(self).state()
                    && provider.peer == self.local
                    && key_count(self.state().providers, provider.key) == self.max_per_key
                    && !has_provider(self.state().providers, provider.key, provider.peer),
                _ => false,
            },
    {
        proof { assert(self.log@.take(self.log@.len() as int) =~= self.log@); }
        let ghost pre = self.state();
        let ghost value = provider@;
        let is_local = provider.peer.equal(&self.local);
        let existing = self.find_provider(provider.key, provider.peer);
        let local_index = self.find_provided(provider.key);
        let key_index = self.find_key(provider.key);
        let count = self.count_providers(provider.key);
        proof { lemma_count_bound(pre, provider.key); }
        proof { lemma_provided_link(pre, provider.key); }
        if key_index.is_none() && self.provider_keys.len() == self.max_provider_keys {
            return Err(Error::MaxProvidedKeys);
        }
        if is_local && existing.is_none() && count == self.max_per_key {
            return Err(Error::MaxProvidersPerKey);
        }
        let ghost ws = Seq::<Write>::empty();
        if key_index.is_none() {
            self.provider_keys.push(provider.key);
            proof {
                ws = ws.push(Write::ProviderKey { key: provider.key });
                lemma_push_members(pre.provider_keys, provider.key);
                assert(self.provider_keys@[pre.provider_keys.len() as int] == provider.key);
                assert(self.provider_keys@.contains(provider.key));
            }
        }
        proof {
            match key_index {
                Some(i) => {
                    assert(self.provider_keys@[i as int] == provider.key);
                    assert(self.provider_keys@.contains(provider.key));
                },
                None => {},
            }
            assert(self.provider_keys@.no_duplicates());
            assert(self.provider_keys.len() <= self.max_provider_keys);
            assert forall|k: Distance| #![auto] pre.provider_keys.contains(k) implies self.provider_keys@.contains(k) by {}
        }
        match existing {
            Some(i) => {
                if is_local {
                    proof {
                        assert(pre.providers[i as int].key == value.key);
                        assert(pre.providers[i as int].peer == pre.local);
                        assert(has_provider(pre.providers, value.key, pre.local));
                        assert(has_provider(pre.provided, value.key, pre.local));
                    }
                    let copy = provider.copy();
                    // Coherence establishes existence of the same local entry.
                    match local_index {
                        Some(j) => {
                            proof { assert(pre.provided[j as int].key == value.key); }
                            self.provided.set(j, copy);
                            proof {
                                assert(providers(self.provided@) =~= pre.provided.update(j as int, value));
                                ws = ws.push(Write::ProvidedSet { index: j as int, value });
                            }
                        },
                        None => { proof { assert(false); } },
                    }
                }
                self.providers.set(i, provider);
                proof {
                    assert(providers(self.providers@) =~= pre.providers.update(i as int, value));
                    lemma_provider_set_transition(pre, self.state(), i as int, value, local_index);
                    ws = ws.push(Write::ProviderSet { index: i as int, value });
                    reveal_with_fuel(writes, 8);
                    let log = self.close(pre, ws, Action::ProviderPut { value });
                    self.log = Ghost(log);
                }
            },
            None => {
                if count == self.max_per_key {
                    proof {
                        reveal_with_fuel(writes, 8);
                        assert(self.provider_keys@.contains(provider.key));
                        lemma_provider_ignore_transition(pre, self.state(), provider.key);
                        let log = self.close(pre, ws, Action::ProviderIgnored { key: provider.key });
                        self.log = Ghost(log);
                        assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
                    }
                    return Ok(ProviderAdmission::Ignored);
                }
                if is_local {
                    self.provided.push(provider.copy());
                    proof {
                        assert(providers(self.provided@) =~= pre.provided.push(value));
                        ws = ws.push(Write::ProvidedInsert { value });
                    }
                }
                self.providers.push(provider);
                proof {
                    assert(providers(self.providers@) =~= pre.providers.push(value));
                    lemma_provider_append_transition(pre, self.state(), value);
                    ws = ws.push(Write::ProviderInsert { value });
                    reveal_with_fuel(writes, 8);
                    let log = self.close(pre, ws, Action::ProviderPut { value });
                    self.log = Ghost(log);
                }
            },
        }
        proof { assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@); }
        Ok(ProviderAdmission::Stored)
    }

    /// stop_providing uses this local removal. It has no access to remote stores
    /// and does not cancel a job's already-collected snapshot or queued RPC.
    pub fn remove_provider(&mut self, key: Distance, peer: Distance)
        requires old(self).inv(),
        ensures self.inv(), self.initial == old(self).initial,
            same_limits(old(self).state(), self.state()),
            !has_provider(self.state().providers, key, peer),
            peer == self.local ==> !has_provider(self.state().provided, key, peer),
            step(old(self).state(), self.state(), Action::ProviderRemove { key, peer }),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
    {
        let ghost pre = self.state();
        let existing = self.find_provider(key, peer);
        let local_index = self.find_provided(key);
        let key_index = self.find_key(key);
        let count = self.count_providers(key);
        proof { lemma_provided_link(pre, key); }
        let ghost ws = Seq::<Write>::empty();
        if let Some(i) = existing {
            proof {
                assert(pre.providers[i as int].key == key && pre.providers[i as int].peer == peer);
                if peer == pre.local {
                    assert(has_provider(pre.providers, key, pre.local));
                    assert(has_provider(pre.provided, key, pre.local));
                    assert(local_index.is_some());
                }
            }
            self.providers.remove(i);
            proof {
                assert(providers(self.providers@) =~= remove_at(pre.providers, i as int));
                lemma_remove_members(pre.providers, i as int);
                lemma_provider_without(pre.providers, i as int);
                lemma_provider_remove_unique(pre.providers, i as int);
                lemma_count_remove(pre.providers, i as int);
                ws = ws.push(Write::ProviderRemove { index: i as int });
            }
            if peer.equal(&self.local) {
                match local_index {
                    Some(j) => {
                        proof {
                            assert(pre.provided.contains(pre.provided[j as int]));
                            assert(pre.provided[j as int].peer == pre.local);
                            lemma_provider_index(pre.providers, i as int);
                            assert(pre.provided[j as int] == pre.providers[i as int]);
                        }
                        self.provided.remove(j);
                        proof {
                            assert(providers(self.provided@) =~= remove_at(pre.provided, j as int));
                            lemma_remove_members(pre.provided, j as int);
                            lemma_provider_without(pre.provided, j as int);
                            lemma_provider_remove_unique(pre.provided, j as int);
                            ws = ws.push(Write::ProvidedRemove { index: j as int });
                        }
                    },
                    None => { proof { assert(false); } },
                }
            }
        }
        // Also remove an empty key left by a zero-capacity admission.
        if count == 0 || (count == 1 && existing.is_some()) {
            if let Some(i) = key_index {
                self.provider_keys.remove(i);
                proof {
                    assert(self.provider_keys@ =~= remove_at(pre.provider_keys, i as int));
                    lemma_remove_members(pre.provider_keys, i as int);
                    lemma_remove_unique(pre.provider_keys, i as int);
                    assert(key_count(self.state().providers, key) == 0);
                    lemma_count_zero(self.state().providers, key);
                    assert forall|j: int| #![auto] 0 <= j < self.state().providers.len()
                        implies self.provider_keys@.contains(self.state().providers[j].key) by {
                        let p = self.state().providers[j];
                        assert(self.state().providers.contains(p));
                        assert(pre.providers.contains(p));
                        let k = choose|k: int| 0 <= k < pre.providers.len() && pre.providers[k] == p;
                        assert(pre.provider_keys.contains(p.key));
                        let t = choose|t: int| 0 <= t < pre.provider_keys.len() && pre.provider_keys[t] == p.key;
                        assert(p.key != key);
                        assert(t != i);
                    }
                    ws = ws.push(Write::ProviderKeyRemove { index: i as int });
                }
            }
        }
        proof {
            reveal_with_fuel(writes, 8);
            lemma_provider_members(self.state().providers, key, peer);
            assert forall|j: int| #![auto] 0 <= j < self.state().providers.len() implies
                self.provider_keys@.contains(self.state().providers[j].key)
                    && key_count(self.state().providers, self.state().providers[j].key) <= self.max_per_key by {
                let p = self.state().providers[j];
                assert(self.state().providers.contains(p));
                assert(pre.providers.contains(p));
                let k = choose|k: int| 0 <= k < pre.providers.len() && pre.providers[k] == p;
                assert(pre.provider_keys.contains(p.key));
                assert(key_count(self.state().providers, p.key) <= key_count(pre.providers, p.key));
            }
            assert forall|p: ProviderValue| #![auto] self.state().provided.contains(p) <==>
                (self.state().providers.contains(p) && p.peer == self.local) by {
                assert(pre.provided.contains(p) == (pre.providers.contains(p) && p.peer == pre.local));
            }
            let log = self.close(pre, ws, Action::ProviderRemove { key, peer });
            self.log = Ghost(log);
            lemma_provided_link(self.state(), key);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }
}

} // verus!
