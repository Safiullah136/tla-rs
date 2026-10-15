//! Snapshot jobs use the corrected jobs.rs policy: validate the entire current
//! value before deleting or emitting a snapshot. Provider equality here includes
//! expiry/addresses, unlike upstream ProviderRecord's key/provider-only Eq.
//! Local stop/removal invalidates unsent snapshots; already queued RPCs and
//! remote entries are not revoked. Polling fairness, job/query capacity, interval
//! slack, and accepting reachable destinations remain liveness assumptions.
use vstd::prelude::*;
use super::memory::*;
use super::time::{expired, is_expired};
use super::super::model::Distance;

verus! {

pub fn bytes_equal(a: &Vec<u8>, b: &Vec<u8>) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}
pub fn publisher_equal(a: Option<Distance>, b: Option<Distance>) -> (equal: bool)
    ensures equal == (a == b),
{
    match (a, b) { (Some(a), Some(b)) => a.equal(&b), (None, None) => true, _ => false }
}
pub fn record_equal(a: &Record, b: &Record) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    a.key.equal(&b.key) && publisher_equal(a.publisher, b.publisher)
        && a.expires == b.expires && bytes_equal(&a.value, &b.value)
}
pub fn provider_equal(a: &Provider, b: &Provider) -> (equal: bool)
    ensures equal == (a@ == b@),
{
    a.key.equal(&b.key) && a.peer.equal(&b.peer) && a.expires == b.expires
        && bytes_equal(&a.addresses, &b.addresses)
}
pub fn contains_key(keys: &Vec<Distance>, key: Distance) -> (found: bool)
    ensures found == keys@.contains(key),
{
    let mut i = 0;
    while i < keys.len()
        invariant i <= keys.len(), forall|j: int| 0 <= j < i ==> keys@[j] != key,
        decreases keys.len() - i,
    {
        if keys[i].equal(&key) { return true; }
        i += 1;
    }
    false
}

pub struct State {
    pub records: Seq<Value>,
    pub providers: Seq<ProviderValue>,
    pub skipped: Seq<Distance>,
    pub running: bool,
    pub next_due: u64,
    pub interval: u64,
    pub default_expiry: Option<u64>,
}
pub enum Write {
    Records { values: Seq<Value> }, Providers { values: Seq<ProviderValue> },
    DefaultExpiry { value: Option<u64> }, Running { value: bool },
    Skip { key: Distance }, ClearSkipped,
    RecordPop, ProviderPop, Deadline { next_due: u64 },
}
pub enum Action { Start { now: u64 }, Skip { key: Distance }, TakeRecord, TakeProvider, Sleep { now: u64 } }
pub struct Segment { pub writes: Seq<Write>, pub action: Action }
pub open spec fn wf(s: State) -> bool {
    s.interval > 0 && s.skipped.no_duplicates()
        && (!s.running ==> s.records.len() == 0 && s.providers.len() == 0)
}
pub open spec fn apply(s: State, w: Write) -> State {
    match w {
        Write::Records { values } => State { records: values, ..s },
        Write::Providers { values } => State { providers: values, ..s },
        Write::DefaultExpiry { value } => State { default_expiry: value, ..s },
        Write::Running { value } => State { running: value, ..s },
        Write::Skip { key } => State { skipped: s.skipped.push(key), ..s },
        Write::ClearSkipped => State { skipped: Seq::empty(), ..s },
        Write::RecordPop => State { records: s.records.drop_last(), ..s },
        Write::ProviderPop => State { providers: s.providers.drop_last(), ..s },
        Write::Deadline { next_due } => State { next_due, ..s },
    }
}
pub open spec fn writes(s: State, ws: Seq<Write>) -> State
    decreases ws.len(),
{ if ws.len() == 0 { s } else { apply(writes(s, ws.drop_last()), ws.last()) } }
pub open spec fn step(pre: State, post: State, a: Action) -> bool {
    match a {
        Action::Start { now } => !pre.running && now >= pre.next_due && post.running
            && post.next_due == pre.next_due && post.interval == pre.interval && post.skipped.len() == 0,
        Action::Skip { key } => !pre.skipped.contains(key) && post == State { skipped: pre.skipped.push(key), ..pre },
        Action::TakeRecord => pre.running && pre.records.len() > 0 && post == State { records: pre.records.drop_last(), ..pre },
        Action::TakeProvider => pre.running && pre.providers.len() > 0 && post == State { providers: pre.providers.drop_last(), ..pre },
        Action::Sleep { now } => pre.running && pre.records.len() == 0 && pre.providers.len() == 0
            && now as int + pre.interval as int <= u64::MAX
            && post == State { running: false, next_due: (now + pre.interval) as u64, ..pre },
    }
}
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{ if log.len() == 0 { initial } else { writes(replay(initial, log.drop_last()), log.last().writes) } }
pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) } else { log_wf(initial, log.drop_last())
        && step(replay(initial, log.drop_last()), replay(initial, log), log.last().action) }
}
pub proof fn replay_wf(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log), ensures wf(replay(initial, log)),
    decreases log.len(),
{ if log.len() > 0 { replay_wf(initial, log.drop_last()); } }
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
    ensures forall|i: int| 0 <= i < log.len() ==> step(replay(initial, log.take(i)),
        replay(initial, log.take(i + 1)), #[trigger] log[i].action),
        forall|i: int| 0 <= i <= log.len() ==> wf(replay(initial, #[trigger] log.take(i))),
{
    assert forall|i: int| 0 <= i < log.len() implies step(replay(initial, log.take(i)),
        replay(initial, log.take(i + 1)), #[trigger] log[i].action) by {
        prefix(initial, log, i + 1); assert(log.take(i + 1).drop_last() =~= log.take(i));
    }
    assert forall|i: int| 0 <= i <= log.len() implies wf(replay(initial, #[trigger] log.take(i))) by {
        prefix(initial, log, i); replay_wf(initial, log.take(i));
    }
}

pub struct Job {
    pub records: Vec<Record>,
    pub providers: Vec<Provider>,
    pub skipped: Vec<Distance>,
    pub running: bool,
    pub next_due: u64,
    pub interval: u64,
    pub default_expiry: Option<u64>,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}
impl Job {
    pub open spec fn state(self) -> State {
        State { records: values(self.records@), providers: providers(self.providers@), running: self.running,
            skipped: self.skipped@, next_due: self.next_due, interval: self.interval, default_expiry: self.default_expiry }
    }
    pub open spec fn inv(self) -> bool {
        wf(self.state()) && log_wf(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.state()
    }
    pub fn new(next_due: u64, interval: u64) -> (j: Self)
        requires interval > 0,
        ensures j.inv(), !j.running, j.next_due == next_due, j.interval == interval,
    {
        let ghost initial = State { records: Seq::empty(), providers: Seq::empty(), running: false,
            skipped: Seq::empty(), next_due, interval, default_expiry: None };
        proof {
            assert(values(Seq::<Record>::empty()) =~= Seq::<Value>::empty());
            assert(providers(Seq::<Provider>::empty()) =~= Seq::<ProviderValue>::empty());
            assert(wf(initial));
        }
        Self { records: Vec::new(), providers: Vec::new(), running: false, next_due, interval,
            skipped: Vec::new(), default_expiry: None, initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }
    proof fn close(&self, pre: State, ws: Seq<Write>, action: Action) -> (log: Seq<Segment>)
        requires log_wf(self.initial@, self.log@), replay(self.initial@, self.log@) == pre,
            self.state() == writes(pre, ws), step(pre, self.state(), action),
        ensures wf(self.state()), log_wf(self.initial@, log),
            replay(self.initial@, log) == self.state(),
            log == self.log@.push(Segment { writes: ws, action }),
    {
        replay_wf(self.initial@, self.log@);
        let ghost log = self.log@.push(Segment { writes: ws, action });
        assert(log.drop_last() =~= self.log@);
        log
    }
    pub fn skip(&mut self, key: Distance)
        requires old(self).inv(), old(self).skipped.len() < usize::MAX,
        ensures self.inv(), self.skipped@.contains(key),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
    {
        if !contains_key(&self.skipped, key) {
            let ghost pre = self.state();
            self.skipped.push(key);
            proof {
                lemma_push_members(pre.skipped, key);
                assert(self.skipped@[pre.skipped.len() as int] == key);
                assert(self.skipped@.contains(key));
                reveal_with_fuel(writes, 4);
                let log = self.close(pre, seq![Write::Skip { key }], Action::Skip { key });
                self.log = Ghost(log);
            }
        }
        proof { assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@); }
    }
    /// Reverse vector storage makes pop move the next record without a second
    /// allocation or a clone. Upstream map iteration order is unspecified.
    pub fn start(&mut self, store: &Store, provider_job: bool, publish: bool,
        now: u64, default_expiry: Option<u64>)
        requires old(self).inv(), store.inv(), !old(self).running, now >= old(self).next_due,
        ensures self.inv(), self.running, self.initial == old(self).initial,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            self.default_expiry == if publish { default_expiry } else { None },
            forall|r: Value| #![auto] self.state().records.contains(r) <==>
                !provider_job && store.state().records.contains(r)
                    && !old(self).skipped@.contains(r.key) && (publish || r.publisher != Some(store.local)),
            forall|p: ProviderValue| #![auto] self.state().providers.contains(p) <==>
                provider_job && store.state().provided.contains(p),
            self.skipped.len() == 0,
    {
        let ghost pre = self.state();
        let mut records = Vec::with_capacity(if provider_job { 0 } else { store.records.len() });
        let mut providers_out = Vec::with_capacity(if provider_job { store.provided.len() } else { 0 });
        proof {
            lemma_values_projection(store.records@);
            lemma_providers_projection(store.provided@);
            assert(values(records@) =~= Seq::<Value>::empty());
            assert(providers(providers_out@) =~= Seq::<ProviderValue>::empty());
        }
        if provider_job {
            let mut i = store.provided.len();
            while i > 0
                invariant i <= store.provided.len(),
                    forall|p: ProviderValue| providers(providers_out@).contains(p) <==>
                        exists|j: int| #![auto] i <= j < store.provided.len() && store.provided@[j]@ == p,
                decreases i,
            {
                let ghost before = providers(providers_out@);
                let ghost previous_i = i;
                i -= 1;
                providers_out.push(store.provided[i].copy());
                proof {
                    assert(providers(providers_out@) =~= before.push(store.provided@[i as int]@));
                    lemma_push_members(before, store.provided@[i as int]@);
                    assert forall|p: ProviderValue| providers(providers_out@).contains(p) <==>
                        (exists|j: int| #![auto] i <= j < store.provided.len() && store.provided@[j]@ == p) by {
                        if exists|j: int| #![auto] i <= j < store.provided.len() && store.provided@[j]@ == p {
                            let j = choose|j: int| #![auto] i <= j < store.provided.len() && store.provided@[j]@ == p;
                            if j != i { assert(previous_i <= j); assert(before.contains(p)); }
                            else {
                                assert(providers(providers_out@)[before.len() as int] == p);
                                assert(providers(providers_out@).contains(p));
                            }
                        }
                        if before.contains(p) {
                            let j = choose|j: int| #![auto] previous_i <= j < store.provided.len() && store.provided@[j]@ == p;
                            assert(i <= j);
                        } else if providers(providers_out@).contains(p) {
                            assert(store.provided@[i as int]@ == p);
                            assert(exists|j: int| #![auto] i <= j < store.provided.len() && store.provided@[j]@ == p);
                        }
                    }
                }
            }
        } else {
            let mut i = store.records.len();
            while i > 0
                invariant i <= store.records.len(),
                    forall|r: Value| #![auto] values(records@).contains(r) <==>
                        (exists|j: int| #![auto] i <= j < store.records.len() && store.records@[j]@ == r)
                            && !self.skipped@.contains(r.key) && (publish || r.publisher != Some(store.local)),
                decreases i,
            {
                let ghost before = values(records@);
                let ghost previous_i = i;
                i -= 1;
                let r = &store.records[i];
                let local = publisher_equal(r.publisher, Some(store.local));
                if !contains_key(&self.skipped, r.key) && (publish || !local) {
                    records.push(r.copy());
                    proof {
                        assert(values(records@) =~= before.push(r@));
                        lemma_push_members(before, r@);
                    }
                }
                proof {
                    assert forall|v: Value| #![auto] values(records@).contains(v) <==>
                        ((exists|j: int| #![auto] i <= j < store.records.len() && store.records@[j]@ == v)
                            && !self.skipped@.contains(v.key) && (publish || v.publisher != Some(store.local))) by {
                        if (exists|j: int| #![auto] i <= j < store.records.len() && store.records@[j]@ == v)
                            && !self.skipped@.contains(v.key) && (publish || v.publisher != Some(store.local)) {
                            let j = choose|j: int| #![auto] i <= j < store.records.len() && store.records@[j]@ == v;
                            if j != i { assert(previous_i <= j); assert(before.contains(v)); }
                            else {
                                assert(r@ == v);
                                assert(values(records@)[before.len() as int] == v);
                                assert(values(records@).contains(v));
                            }
                        }
                        if before.contains(v) {
                            let j = choose|j: int| #![auto] previous_i <= j < store.records.len() && store.records@[j]@ == v;
                            assert(i <= j);
                        } else if values(records@).contains(v) {
                            assert(r@ == v);
                            assert(exists|j: int| #![auto] i <= j < store.records.len() && store.records@[j]@ == v);
                        }
                    }
                }
            }
        }
        proof {
            lemma_values_projection(store.records@);
            lemma_providers_projection(store.provided@);
            assert forall|r: Value| #![auto] values(records@).contains(r) <==>
                (!provider_job && store.state().records.contains(r)
                    && !pre.skipped.contains(r.key) && (publish || r.publisher != Some(store.local))) by {}
            assert forall|p: ProviderValue| providers(providers_out@).contains(p) <==>
                (provider_job && store.state().provided.contains(p)) by {}
        }
        self.records = records;
        let ghost ws = seq![Write::Records { values: values(self.records@) }];
        self.providers = providers_out;
        let ghost ws = ws.push(Write::Providers { values: providers(self.providers@) });
        self.default_expiry = if publish { default_expiry } else { None };
        let ghost ws = ws.push(Write::DefaultExpiry { value: self.default_expiry });
        self.skipped.clear();
        let ghost ws = ws.push(Write::ClearSkipped);
        self.running = true;
        let ghost ws = ws.push(Write::Running { value: true });
        proof {
            reveal_with_fuel(writes, 8);
            let log = self.close(pre, ws, Action::Start { now });
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }
    /// Consumes one snapshot entry; None means stale/expired, not job exhaustion.
    /// The host repeats until an emission or exhaustion, exactly as jobs.rs poll.
    pub fn take_record(&mut self, store: &mut Store, now: u64) -> (out: Option<Record>)
        requires old(self).inv(), old(store).inv(), old(self).running, old(self).records.len() > 0,
        ensures self.inv(), store.inv(), self.initial == old(self).initial, store.initial == old(store).initial,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            store.log@.take(old(store).log@.len() as int) == old(store).log@,
            self.records.len() + 1 == old(self).records.len(),
            forall|r: Value| #![auto] old(store).state().records.contains(r) && !expired(r.expires, now)
                ==> store.state().records.contains(r),
            match out {
                Some(r) => !expired(r.expires, now) && r.key == old(self).state().records.last().key
                    && r.value@ == old(self).state().records.last().value
                    && old(store).state().records.contains(old(self).state().records.last()),
                None => true,
            },
    {
        let ghost pre = self.state();
        let mut r = self.records.pop().unwrap();
        proof {
            reveal_with_fuel(writes, 4);
            assert(r@ == pre.records.last());
            assert(values(self.records@) =~= pre.records.drop_last());
            let log = self.close(pre, seq![Write::RecordPop], Action::TakeRecord);
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            assert(store.log@.take(store.log@.len() as int) =~= store.log@);
        }
        let i = match store.find_record(r.key) { Some(i) => i, None => return None };
        if !record_equal(&store.records[i], &r) { return None; }
        proof {
            assert(store.state().records[i as int] == r@);
            lemma_record_index(store.state().records, i as int);
            assert(old(store).state().records.contains(pre.records.last()));
        }
        if is_expired(r.expires, now) { store.remove(r.key); return None; }
        if publisher_equal(r.publisher, Some(store.local)) && r.expires.is_none() {
            r.expires = self.default_expiry;
        }
        if is_expired(r.expires, now) { None } else { Some(r) }
    }
    pub fn take_provider(&mut self, store: &mut Store, now: u64) -> (out: Option<Provider>)
        requires old(self).inv(), old(store).inv(), old(self).running, old(self).providers.len() > 0,
        ensures self.inv(), store.inv(), self.initial == old(self).initial, store.initial == old(store).initial,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            store.log@.take(old(store).log@.len() as int) == old(store).log@,
            self.providers.len() + 1 == old(self).providers.len(),
            forall|p: ProviderValue| #![auto] old(store).state().providers.contains(p) && !expired(p.expires, now)
                ==> store.state().providers.contains(p),
            match out { Some(p) => !expired(p.expires, now) && p@ == old(self).state().providers.last()
                && old(store).state().provided.contains(p@), None => true },
    {
        let ghost pre = self.state();
        let p = self.providers.pop().unwrap();
        proof {
            reveal_with_fuel(writes, 4);
            assert(p@ == pre.providers.last());
            assert(providers(self.providers@) =~= pre.providers.drop_last());
            let log = self.close(pre, seq![Write::ProviderPop], Action::TakeProvider);
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
            assert(store.log@.take(store.log@.len() as int) =~= store.log@);
        }
        // Iterating the local index is faithful to the allocation-free generic
        // corrected RecordStore::provided().any() guard.
        let mut i = 0;
        while i < store.provided.len()
            invariant i <= store.provided.len(), self.inv(), store.inv(),
                pre == old(self).state(), pre.providers.len() > 0,
                p@ == pre.providers.last(),
                self.providers.len() + 1 == old(self).providers.len(),
                store.log@.take(old(store).log@.len() as int) == old(store).log@,
                store.state() == old(store).state(), store.initial == old(store).initial,
                store.log@ == old(store).log@,
                self.state().providers == pre.providers.drop_last(),
                self.initial == old(self).initial,
                self.log@.take(old(self).log@.len() as int) == old(self).log@,
                forall|j: int| #![auto] 0 <= j < i ==> store.provided@[j]@ != p@,
            decreases store.provided.len() - i,
        {
            if provider_equal(&store.provided[i], &p) {
                proof {
                    assert(store.state().provided[i as int] == p@);
                    assert(store.state().provided.contains(p@));
                    assert(store.state().providers.contains(p@));
                    let j = choose|j: int| 0 <= j < store.state().providers.len()
                        && store.state().providers[j] == p@;
                    lemma_provider_index(store.state().providers, j);
                }
                if is_expired(p.expires, now) { store.remove_provider(p.key, p.peer); return None; }
                return Some(p);
            }
            i += 1;
        }
        None
    }
    pub fn sleep(&mut self, now: u64)
        requires old(self).inv(), old(self).running, old(self).records.len() == 0, old(self).providers.len() == 0,
            now as int + old(self).interval as int <= u64::MAX,
        ensures self.inv(), !self.running, self.next_due == now + self.interval,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
    {
        let ghost pre = self.state();
        self.next_due = now + self.interval;
        let ghost ws = seq![Write::Deadline { next_due: self.next_due }];
        self.running = false;
        let ghost ws = ws.push(Write::Running { value: false });
        proof {
            reveal_with_fuel(writes, 5);
            let log = self.close(pre, ws, Action::Sleep { now });
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }
}

} // verus!
