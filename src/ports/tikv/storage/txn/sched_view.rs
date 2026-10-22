//! [T2-4b (b1)] The scheduler's fine-grained invariant: the state the concurrent scheduler's authorities will read
//! (`SchedView`: every slot's contexts as views, the allocator, the latches' value `LView`, the pool's tasks, the
//! commands between their dequeue and the release of their latches), the invariant over it (`inv`: the text of the
//! sequential `sched_inv`, coupling.md §4.9, with the one admitted command of `inv_mod` generalized to the set of
//! releasing commands), and its preservation one step at a time — a latch step of one context (`clatch.rs`), a
//! context inserted, changed or removed under its slot, a pool push or pop, a release step, a release finished.
//! Nothing here is exec; the concurrent scheduler (T2-4b (b2)–(b3)) keeps `inv` of its authorities' value with
//! these lemmas. Record: docs/ghost-log/tikv/coupling.md §4.12.

use vstd::prelude::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::resource::Loc;
use crate::ports::tikv::surface::views::HashSlice;
use super::latch::{LView, Lock, hash_set, lemma_first_some_contains};
use super::clatch::{SlotStep, StepKind, StepPre, PreKind, valid_step, pre_facts, step_keep, lemma_step_view, lemma_step_keeps_others};
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num, cmd_covers};
use super::task::Task;

verus! {

/// What the invariant reads of a context: its lock, its tokens (location and map), its task, the flags
/// (`scheduler.rs::ctx_view` reads it off a `TaskContext`; the verifier panics when that type is named in a
/// signature outside its module).
pub ghost struct CtxView {
    pub lock: Lock,
    pub toks_id: Loc,
    pub toks: IMap<u64, HashSlice>,
    pub task: Option<Task>,
    pub owned: bool,
    pub cb_some: bool,
    pub pr_none: bool,
    pub woken_empty: bool,
    /// The command parked at its pending hash (its last acquire step pushed it behind the front): until its next
    /// acquire step it is queued there, behind the front or — once the owner ahead released — at the front with the
    /// token still in the slot. A ghost flag of the context (`TaskContext::parked`).
    pub parked: bool,
}

/// The scheduler's state as the invariant reads it.
pub ghost struct SchedView {
    /// The task slots: the contexts by cid, slot by slot (`TASKS_SLOTS_NUM` slots).
    pub slots: Seq<Map<u64, CtxView>>,
    /// The cid allocator.
    pub id_alloc: u64,
    /// The latches' value.
    pub lat: LView,
    /// The pool's ready tasks.
    pub pool: Seq<Task>,
    /// The commands between their dequeue and the release of their latches: the lock being released and how many of
    /// its owned hashes are released already.
    pub releasing: IMap<u64, (Lock, int)>,
    /// The commands woken by a release (the new front of a released hash) whose wake-up has not reached them yet: a
    /// releaser hands the woken command's handler a token; the invariant keeps the command ready meanwhile.
    pub woken: ISet<u64>,
    /// The cids issued by the allocator and not yet slotted (`gen_id` hands the scheduling thread a token; the
    /// invariant keeps the cid unused meanwhile).
    pub issued: ISet<u64>,
    /// The tasks taken out of their contexts (`on_schedule`) and not yet finished, with whether the task is in the
    /// pool: the task's holder (the pool, or the executing thread) has a token; the invariant keeps the context
    /// slotted with no task and all latches held, the task its own, and a task not flagged pooled out of the pool.
    pub taken: IMap<u64, (Task, bool)>,
}

impl SchedView {
    pub open spec fn slotted(&self, cid: u64) -> bool { self.slots[id_index_spec(cid)].contains_key(cid) }
    pub open spec fn ctx_of(&self, cid: u64) -> CtxView { self.slots[id_index_spec(cid)][cid] }

    /// The context's tokens are those of its owned hashes, of the store's map.
    pub open spec fn holds(&self, c: CtxView) -> bool {
        &&& c.toks_id == self.lat.tok_id
        &&& c.toks.dom() == hash_set(c.lock.owned())
    }

    /// A parked context: `lock_ok`, queued at its pending hash; if it has come to front it, the token is in the slot.
    pub open spec fn parked_ok(&self, cid: u64, c: CtxView) -> bool {
        let hn = c.lock.hashes()[c.lock.owned_count as int];
        &&& self.lat.lock_ok(c.lock, cid)
        &&& c.lock.owned_count < c.lock.hashes().len()
        &&& self.lat.queued(hn, cid)
        &&& (self.lat.owner(hn) == Some(cid) ==> !self.lat.collected(hn))
    }

    /// An unparked context: `lock_ok`, not queued at its pending hash (so `lock_ready`).
    pub open spec fn unparked_ok(&self, cid: u64, c: CtxView) -> bool {
        &&& self.lat.lock_ok(c.lock, cid)
        &&& (c.lock.owned_count < c.lock.hashes().len() ==> !self.lat.queued(c.lock.hashes()[c.lock.owned_count as int], cid))
    }

    /// A context's state (coupling.md §4.9 `ctx_ok`; `lock_ready ∨ lock_waiting` split by the parked flag, so that a
    /// thread knows which from its own context: unparked, it is not queued at its pending hash; parked, it is).
    pub open spec fn ctx_ok(&self, cid: u64, c: CtxView) -> bool {
        &&& c.lock.wf()
        &&& self.holds(c)
        &&& (!c.parked ==> self.unparked_ok(cid, c))
        &&& (c.parked ==> self.parked_ok(cid, c))
        &&& c.woken_empty
        &&& (!c.owned ==> c.cb_some)
        &&& (c.task is None ==> c.lock.owned_count == c.lock.hashes().len())
        &&& (c.task is Some ==> c.task.unwrap().spec_cid() == cid && c.task.unwrap().has_cmd() && cmd_covers(c.task.unwrap().spec_cmd(), c.lock))
        &&& c.pr_none
    }

    /// The slots and the pool (coupling.md §4.9 `slots_ok`).
    pub open spec fn slots_ok(&self) -> bool {
        &&& self.lat.wf()
        &&& self.slots.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.slots[s]).dom().finite()
        &&& forall|s: int, cid: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.slots[s].contains_key(cid) ==>
            s == id_index_spec(cid) && self.ctx_ok(cid, self.slots[s][cid]) && cid <= self.id_alloc
        &&& forall|i: int| 0 <= i < self.pool.len() ==> {
            let cid = (#[trigger] self.pool[i]).spec_cid();
            &&& self.slotted(cid)
            &&& self.ctx_of(cid).task is None
            &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
            &&& self.pool[i].has_cmd()
            &&& cmd_covers(self.pool[i].spec_cmd(), self.ctx_of(cid).lock)
        }
        &&& forall|i: int, i2: int| 0 <= i < self.pool.len() && 0 <= i2 < self.pool.len() && i != i2 ==>
            (#[trigger] self.pool[i]).spec_cid() != (#[trigger] self.pool[i2]).spec_cid()
    }

    /// A releasing command: not slotted, not in the pool; its lock well formed; the owned hashes from the index on
    /// still fronted by it and collected; it is queued nowhere else.
    pub open spec fn releasing_ok(&self, cid: u64, lock: Lock, j: int) -> bool {
        &&& lock.wf() && 0 <= j <= lock.owned_count
        &&& !self.slotted(cid) && cid <= self.id_alloc
        &&& forall|i: int| 0 <= i < self.pool.len() ==> (#[trigger] self.pool[i]).spec_cid() != cid
        &&& forall|m: int| j <= m < lock.owned_count ==> self.lat.owner(#[trigger] lock.hashes()[m]) == Some(cid) && self.lat.collected(lock.hashes()[m])
        &&& forall|m: int| (0 <= m < j || lock.owned_count <= m < lock.hashes().len()) ==> !self.lat.queued(#[trigger] lock.hashes()[m], cid)
    }

    /// The invariant (coupling.md §4.9 `sched_inv`, the admitted command generalized to the releasing set).
    pub open spec fn inv(&self) -> bool {
        &&& self.slots_ok()
        &&& forall|c: u64| #[trigger] self.releasing.dom().contains(c) ==> self.releasing_ok(c, self.releasing[c].0, self.releasing[c].1)
        &&& forall|c: u64| #[trigger] self.woken.contains(c) ==> self.ready_ctx(c)
        &&& forall|c: u64| #[trigger] self.issued.contains(c) ==> !self.slotted(c) && !self.releasing.dom().contains(c) && c <= self.id_alloc
        &&& forall|c: u64| #[trigger] self.taken.dom().contains(c) ==> self.taken_ok(c, self.taken[c].0)
        &&& forall|i: int| 0 <= i < self.pool.len() ==> {
            let c = (#[trigger] self.pool[i]).spec_cid();
            self.taken.dom().contains(c) && self.taken[c] == (self.pool[i], true)
        }
        &&& forall|h: u64, c: u64| #[trigger] self.lat.queued(h, c) ==>
            (self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h))
            || (self.releasing.dom().contains(c) && self.releasing[c].0.hashes().contains(h))
    }

    /// A taken task: its context slotted with no task (so all latches held), the task its own command covered by
    /// the lock.
    pub open spec fn taken_ok(&self, c: u64, t: Task) -> bool {
        &&& self.slotted(c) && self.ctx_of(c).task is None
        &&& t.spec_cid() == c && t.has_cmd() && cmd_covers(t.spec_cmd(), self.ctx_of(c).lock)
    }

    /// A context at the front of its pending hash (a woken command).
    pub open spec fn ready_ctx(&self, c: u64) -> bool {
        &&& self.slotted(c)
        &&& self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len()
        &&& self.lat.owner(self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int]) == Some(c)
    }

    /// The state with one slot's map replaced.
    pub open spec fn with_slot(&self, s: int, m: Map<u64, CtxView>) -> SchedView {
        SchedView { slots: self.slots.update(s, m), ..*self }
    }

    // -----------------------------------------------------------------------------------------------
    // Reading the invariant
    // -----------------------------------------------------------------------------------------------

    /// A command queued on a hash it is not at the front of: the hash is its pending one.
    pub proof fn lemma_queued_is_pending(&self, c: u64, h: u64)
        requires
            self.slots_ok(), self.slotted(c), self.ctx_of(c).lock.hashes().contains(h),
            self.lat.queued(h, c), self.lat.owner(h) != Some(c),
        ensures
            self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len(),
            h == self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int],
    {
        lemma_slots_num();
        let ctx = self.ctx_of(c);
        assert(self.ctx_ok(c, ctx));
        let j = choose|j: int| 0 <= j < ctx.lock.hashes().len() && ctx.lock.hashes()[j] == h;
        if j < ctx.lock.owned_count {
            assert(self.lat.owner(ctx.lock.hashes()[j]) == Some(c));
        } else if j > ctx.lock.owned_count {
            assert(!self.lat.queued(ctx.lock.hashes()[j], c));
        }
    }

    /// A context fronting its pending hash (woken) is ready to acquire.
    pub proof fn lemma_ready_of_woken(&self, cid: u64)
        requires self.inv(), self.ready_ctx(cid),
        ensures self.lat.lock_ready(self.ctx_of(cid).lock, cid), self.ctx_of(cid).parked,
    {
        lemma_slots_num();
        let c = self.ctx_of(cid);
        assert(self.ctx_ok(cid, c));
        let hn = c.lock.hashes()[c.lock.owned_count as int];
        lemma_first_some_contains(self.lat.queue(hn), hn);
        assert(self.lat.queued(hn, cid));
        assert(c.parked);
        assert(self.parked_ok(cid, c));
    }

    /// An unparked context is ready to acquire.
    pub proof fn lemma_ready_of_unparked(&self, cid: u64)
        requires self.inv(), self.slotted(cid), !self.ctx_of(cid).parked,
        ensures self.lat.lock_ready(self.ctx_of(cid).lock, cid),
    {
        lemma_slots_num();
        assert(self.ctx_ok(cid, self.ctx_of(cid)));
    }

    /// The facts an acquire step of a slotted context at its pending hash needs of the slot's content
    /// (`LatchClient::observe`): read off `ctx_ok`.
    pub proof fn lemma_acq_pre(&self, cid: u64, h: u64)
        requires
            self.inv(), self.slotted(cid), self.lat.lock_ready(self.ctx_of(cid).lock, cid),
            self.ctx_of(cid).lock.owned_count < self.ctx_of(cid).lock.hashes().len(),
            h == self.ctx_of(cid).lock.hashes()[self.ctx_of(cid).lock.owned_count as int],
        ensures pre_facts(StepPre { s: self.lat.slot_of(h), h, who: cid, kind: PreKind::Acq }, self.lat.slots[self.lat.slot_of(h)]),
    {
        lemma_slots_num();
        let c = self.ctx_of(cid);
        assert(self.ctx_ok(cid, c));
        let l = self.lat.slots[self.lat.slot_of(h)];
        assert(self.lat.queue(h) == l@);
        assert(self.lat.collected(h) == l.collected@.contains(h));
        if self.lat.owner(h) == Some(cid) {
            lemma_first_some_contains(l@, h);
            assert(self.lat.queued(h, cid));
            // ready with `cid` at the front: the token is in the slot
            assert(!self.lat.collected(h));
        } else {
            // ready and not at the front: not queued
            assert(!self.lat.queued(h, cid));
        }
    }

    /// The facts a collect step (the woken command whose deadline passed) needs of the slot's content.
    pub proof fn lemma_collect_pre(&self, cid: u64, h: u64)
        requires
            self.inv(), self.slotted(cid),
            self.ctx_of(cid).lock.owned_count < self.ctx_of(cid).lock.hashes().len(),
            h == self.ctx_of(cid).lock.hashes()[self.ctx_of(cid).lock.owned_count as int],
            self.lat.owner(h) == Some(cid),
        ensures pre_facts(StepPre { s: self.lat.slot_of(h), h, who: cid, kind: PreKind::Collect }, self.lat.slots[self.lat.slot_of(h)]),
    {
        lemma_slots_num();
        let c = self.ctx_of(cid);
        assert(self.ctx_ok(cid, c));
        let l = self.lat.slots[self.lat.slot_of(h)];
        lemma_first_some_contains(l@, h);
        assert(self.lat.queued(h, cid));
        assert(!self.lat.collected(h));
    }

    /// The facts a release step of a releasing command needs of the slot's content.
    pub proof fn lemma_rel_pre(&self, cid: u64, lock: Lock, j: int)
        requires self.inv(), self.releasing.dom().contains(cid), self.releasing[cid] == (lock, j), j < lock.owned_count,
        ensures pre_facts(StepPre { s: self.lat.slot_of(lock.hashes()[j]), h: lock.hashes()[j], who: cid, kind: PreKind::Rel { next: None } },
            self.lat.slots[self.lat.slot_of(lock.hashes()[j])]),
    {
        assert(self.releasing_ok(cid, lock, j));
        let h = lock.hashes()[j];
        assert(self.lat.owner(h) == Some(cid) && self.lat.collected(h));
    }

    // -----------------------------------------------------------------------------------------------
    // The steps
    // -----------------------------------------------------------------------------------------------

    /// The context after an acquire step: the lock advanced by one hash if the step owns it, the token of that hash
    /// added (its value the slot's), the rest unchanged.
    pub open spec fn ctx_after_acq(c0: CtxView, st: SlotStep) -> CtxView {
        let owns = st.kind is Own || st.kind is Wake || st.kind is Collect;
        CtxView {
            lock: Lock { required_hashes: c0.lock.required_hashes, owned_count: (c0.lock.owned_count + (if owns { 1int } else { 0int })) as usize },
            toks: if owns { c0.toks.insert(st.h, st.before.toks@@[st.h]) } else { c0.toks },
            parked: st.kind is Park,
            ..c0
        }
    }

    /// A latch step of a slotted context at its pending hash (`acquire`'s `Own` / `Wake` / `Park`, or
    /// `collect_pending`'s `Collect`): the invariant holds of the state after, with the stepping context advanced
    /// as `ctx_after_acq` says; the other contexts are untouched and the ready ones stay ready.
    pub proof fn lemma_inv_acq_step(v0: SchedView, v1: SchedView, st: SlotStep)
        requires
            v0.inv(), v0.slotted(st.who), v0.ctx_of(st.who).task is Some,
            v0.lat.lock_ready(v0.ctx_of(st.who).lock, st.who), // a fresh context, or a woken one (`lemma_ready_of_woken`)
            v0.ctx_of(st.who).lock.owned_count < v0.ctx_of(st.who).lock.hashes().len(),
            v0.ctx_of(st.who).lock.hashes().len() <= usize::MAX, // a `Vec`'s length (the caller reads it)
            st.h == v0.ctx_of(st.who).lock.hashes()[v0.ctx_of(st.who).lock.owned_count as int],
            st.kind is Own || st.kind is Wake || st.kind is Park || st.kind is Collect,
            valid_step(st), st.s == v0.lat.slot_of(st.h), v0.lat.slots[st.s] == st.before,
            v1.lat.slots == v0.lat.slots.update(st.s, st.after), v1.lat.size == v0.lat.size, v1.lat.tok_id == v0.lat.tok_id,
            v1.slots == v0.slots.update(id_index_spec(st.who), v0.slots[id_index_spec(st.who)].insert(st.who, Self::ctx_after_acq(v0.ctx_of(st.who), st))),
            v1.id_alloc == v0.id_alloc, v1.pool == v0.pool, v1.releasing == v0.releasing,
            // the wake-up token, if any, is consumed by the step
            v1.woken == v0.woken.remove(st.who), v1.issued == v0.issued, v1.taken == v0.taken,
        ensures
            v1.inv(), v1.slotted(st.who), v1.ctx_of(st.who) == Self::ctx_after_acq(v0.ctx_of(st.who), st),
            forall|c: u64| c != st.who ==> #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != st.who && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != st.who && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
            (st.kind is Park) ==> v1.lat.lock_waiting(v1.ctx_of(st.who).lock, st.who),
            !(st.kind is Park) ==> v1.lat.lock_ready(v1.ctx_of(st.who).lock, st.who),
    {
        lemma_slots_num();
        let cid = st.who;
        let h = st.h;
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        let c1 = Self::ctx_after_acq(c0, st);
        assert(v0.ctx_ok(cid, c0));
        v0.lat.lemma_slot_of(h);
        lemma_step_view(v0.lat, v1.lat, st);
        let owns = st.kind is Own || st.kind is Wake || st.kind is Collect;
        // the other contexts: untouched, and `ctx_ok` kept (a step by another command)
        assert forall|c: u64| c != cid implies #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) == idx { assert(v1.slots[idx] == v0.slots[idx].insert(cid, c1)); }
            else { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) == idx { assert(v1.slots[idx] == v0.slots[idx].insert(cid, c1)); }
            else { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_ok(c, v1.ctx_of(c)) by {
            let ctx = v0.ctx_of(c);
            assert(v0.ctx_ok(c, ctx));
            lemma_step_keeps_others(v0.lat, v1.lat, st, ctx.lock, c);
            assert(v1.ctx_of(c) == ctx);
            if ctx.parked { assert(v0.parked_ok(c, ctx)); assert(v1.parked_ok(c, ctx)); }
            else { assert(v0.unparked_ok(c, ctx)); assert(v1.unparked_ok(c, ctx)); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) implies v1.ready_ctx(c) by {
            let ctx = v0.ctx_of(c);
            let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
            if hp == h {
                // `c` fronts the step's hash: the step is not `Own` (the hash was free) and the front does not move
                match st.kind {
                    StepKind::Own => { assert(v0.lat.owner(h) is None); },
                    _ => {},
                }
            }
        }
        // the stepping context: its lock
        assert(c1.lock.required_hashes == c0.lock.required_hashes);
        assert(c1.lock.wf());
        let n0 = c0.lock.owned_count as int;
        assert(c0.lock.owned() == c0.lock.hashes().take(n0));
        if owns {
            assert(c1.lock.owned_count == n0 + 1);
            assert(c1.lock.owned() =~= c0.lock.owned().push(h));
            // the owned prefix: the old one fronted by `cid` and collected (untouched: those hashes are not `h`), plus `h`
            assert forall|j: int| 0 <= j < c1.lock.owned_count implies
                v1.lat.owner(#[trigger] c1.lock.hashes()[j]) == Some(cid) && v1.lat.collected(c1.lock.hashes()[j]) by {
                if j < n0 {
                    assert(c1.lock.hashes()[j] < h);
                    assert(v0.lat.owner(c0.lock.hashes()[j]) == Some(cid) && v0.lat.collected(c0.lock.hashes()[j]));
                }
            }
            assert forall|j: int| c1.lock.owned_count < j < c1.lock.hashes().len() implies !v1.lat.queued(#[trigger] c1.lock.hashes()[j], cid) by {
                assert(h < c1.lock.hashes()[j]);
                assert(!v0.lat.queued(c0.lock.hashes()[j], cid));
            }
            if c1.lock.owned_count < c1.lock.hashes().len() {
                assert(h < c1.lock.hashes()[n0 + 1]);
                assert(!v0.lat.queued(c0.lock.hashes()[n0 + 1], cid));
            }
            assert(v1.lat.lock_ready(c1.lock, cid));
            assert(v1.unparked_ok(cid, c1));
            // the tokens: the old ones and `h`'s
            assert forall|h2: u64| #[trigger] c1.toks.dom().contains(h2) == hash_set(c1.lock.owned()).contains(h2) by {
                if h2 == h {
                    assert(c1.lock.owned()[n0] == h);
                } else {
                    assert(c1.toks.dom().contains(h2) == c0.toks.dom().contains(h2));
                    assert(c0.toks.dom().contains(h2) == hash_set(c0.lock.owned()).contains(h2));
                    if c1.lock.owned().contains(h2) {
                        let k = choose|k: int| 0 <= k < c1.lock.owned().len() && c1.lock.owned()[k] == h2;
                        assert(k < n0);
                        assert(c0.lock.owned()[k] == h2);
                    }
                    if c0.lock.owned().contains(h2) {
                        let k = choose|k: int| 0 <= k < c0.lock.owned().len() && c0.lock.owned()[k] == h2;
                        assert(c1.lock.owned()[k] == h2);
                    }
                }
            }
            assert(c1.toks.dom() =~= hash_set(c1.lock.owned()));
        } else {
            assert(c1.lock == c0.lock);
            assert(c1.toks == c0.toks);
            // parked: the owned prefix untouched, `cid` queued behind the front of `h`
            assert forall|j: int| 0 <= j < c1.lock.owned_count implies
                v1.lat.owner(#[trigger] c1.lock.hashes()[j]) == Some(cid) && v1.lat.collected(c1.lock.hashes()[j]) by {
                assert(c1.lock.hashes()[j] < h);
            }
            assert forall|j: int| c1.lock.owned_count < j < c1.lock.hashes().len() implies !v1.lat.queued(#[trigger] c1.lock.hashes()[j], cid) by {
                assert(h < c1.lock.hashes()[j]);
            }
            assert(v1.lat.lock_waiting(c1.lock, cid));
            assert(v1.parked_ok(cid, c1));
        }
        assert(v1.ctx_of(cid) == c1);
        assert(v1.ctx_ok(cid, c1));
        // the slots
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            if c == cid {
                assert(s == idx);
            } else {
                assert(v1.slotted(c) && v0.slotted(c));
                if s == idx { assert(v0.slots[s].contains_key(c)); } else { assert(v1.slots[s] == v0.slots[s]); }
                assert(v1.slots[s][c] == v1.ctx_of(c));
            }
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] v1.slots[s]).dom().finite() by {
            if s == idx { assert(v1.slots[s].dom() =~= v0.slots[s].dom().insert(cid)); } else { assert(v1.slots[s] == v0.slots[s]); }
        }
        // the pool: `cid` is not in it (its task is present)
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& v1.pool[i].has_cmd()
            &&& cmd_covers(v1.pool[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.ctx_of(c).task is None);
            assert(c != cid);
        }
        // the releasing commands: their hashes are fronted by them, so the step's hash is not among them
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            let (lock, j) = v1.releasing[c];
            assert(v0.releasing_ok(c, lock, j));
            assert(c != cid);
            assert forall|m: int| j <= m < lock.owned_count implies v1.lat.owner(#[trigger] lock.hashes()[m]) == Some(c) && v1.lat.collected(lock.hashes()[m]) by {
                if lock.hashes()[m] == h { assert(v0.lat.owner(h) == Some(c)); }
            }
            assert forall|m: int| (0 <= m < j || lock.owned_count <= m < lock.hashes().len()) implies !v1.lat.queued(#[trigger] lock.hashes()[m], c) by {
                if lock.hashes()[m] == h { assert(!v0.lat.queued(h, c)); }
            }
        }
        // the woken commands stay ready (the stepping one's token is consumed)
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by {
            assert(v0.woken.contains(c) && c != cid);
            assert(v0.ready_ctx(c));
        }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            assert(v0.taken_ok(c, v0.taken[c].0));
            assert(c != cid);
        }
        // the queue clause: the new entries are `cid`'s, on `h`, one of its lock's hashes
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            if h2 == h && c == cid {
                assert(c1.lock.hashes()[n0] == h);
            } else if h2 == h {
                assert(v0.lat.queued(h, c));
            } else {
                assert(v0.lat.queued(h2, c));
            }
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
            if c == cid && v0.lat.queued(h2, c) { assert(c0.lock.hashes().contains(h2)); }
        }
    }

    /// A fresh context inserted (`schedule_command`): a cid within the allocator, unslotted, queued nowhere; its lock
    /// fresh (nothing owned), its tokens empty, its task its own command covered by the lock.
    pub proof fn lemma_inv_ctx_insert(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.issued.contains(cid),
            c1.lock.wf(), c1.lock.owned_count == 0, c1.toks_id == v0.lat.tok_id, c1.toks.dom() == ISet::<u64>::empty(),
            c1.task is Some, c1.task.unwrap().spec_cid() == cid, c1.task.unwrap().has_cmd(), cmd_covers(c1.task.unwrap().spec_cmd(), c1.lock),
            c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none, !c1.parked,
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool, v1.releasing == v0.releasing, v1.woken == v0.woken,
            v1.issued == v0.issued.remove(cid), v1.taken == v0.taken,
        ensures
            v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
            forall|c: u64| c != cid ==> #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
        {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        // an issued cid: unslotted, not releasing, so queued nowhere and not in the pool
        assert(!v0.slotted(cid) && !v0.releasing.dom().contains(cid) && cid <= v0.id_alloc);
        assert forall|h: u64| !(#[trigger] v0.lat.queued(h, cid)) by {}
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != cid by {}
        assert forall|c: u64| c != cid implies #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        // the new context is ready: nothing owned, not queued on its first hash
        assert(c1.lock.owned() =~= Seq::<u64>::empty());
        assert(c1.toks.dom() =~= hash_set(c1.lock.owned()));
        assert(v1.lat.lock_ready(c1.lock, cid));
        assert(v1.unparked_ok(cid, c1));
        assert(v1.ctx_ok(cid, c1));
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            if c == cid { assert(s == idx); }
            else {
                if s == idx { assert(v0.slots[s].contains_key(c)); } else { assert(v1.slots[s] == v0.slots[s]); }
                assert(v1.slots[s][c] == v0.slots[s][c]);
                assert(v0.ctx_ok(c, v0.slots[s][c]));
            }
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] v1.slots[s]).dom().finite() by {
            if s == idx { assert(v1.slots[s].dom() =~= v0.slots[s].dom().insert(cid)); } else { assert(v1.slots[s] == v0.slots[s]); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& v1.pool[i].has_cmd()
            &&& cmd_covers(v1.pool[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
            assert(c != cid);
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by {
            assert(v0.ready_ctx(c));
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {
            assert(v0.issued.contains(c) && c != cid);
        }
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            assert(v0.taken_ok(c, v0.taken[c].0));
            assert(c != cid);
        }
    }

    /// A slotted context changed without touching its lock or tokens (`on_schedule`: the task taken and the context
    /// owned; `try_own`; the host's deadline event: the callback taken): the invariant holds of the state after.
    pub proof fn lemma_inv_ctx_update(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid),
            c1.lock == v0.ctx_of(cid).lock, c1.toks == v0.ctx_of(cid).toks, c1.toks_id == v0.ctx_of(cid).toks_id,
            c1.parked == v0.ctx_of(cid).parked,
            c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none,
            c1.task is None ==> c1.lock.owned_count == c1.lock.hashes().len(),
            // the task stays, or is taken (then its token is issued: `taken`)
            c1.task is Some ==> c1.task == v0.ctx_of(cid).task,
            v1.taken == (if c1.task is None && v0.ctx_of(cid).task is Some { v0.taken.insert(cid, (v0.ctx_of(cid).task.unwrap(), false)) } else { v0.taken }),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool, v1.releasing == v0.releasing, v1.woken == v0.woken,
            v1.issued == v0.issued,
        ensures
            v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
            forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        assert forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert(v1.ctx_ok(cid, c1));
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            if c == cid { assert(s == idx); }
            else {
                if s == idx { assert(v0.slots[s].contains_key(c)); } else { assert(v1.slots[s] == v0.slots[s]); }
                assert(v1.slots[s][c] == v0.slots[s][c]);
                assert(v0.ctx_ok(c, v0.slots[s][c]));
            }
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] v1.slots[s]).dom().finite() by {
            if s == idx { assert(v1.slots[s].dom() =~= v0.slots[s].dom().insert(cid)); } else { assert(v1.slots[s] == v0.slots[s]); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& v1.pool[i].has_cmd()
            &&& cmd_covers(v1.pool[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            let c = v1.pool[i].spec_cid();
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); } else { assert(c0.task is None); }
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|c: u64| #[trigger] v0.ready_ctx(c) implies v1.ready_ctx(c) by {
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by {
            assert(v0.ready_ctx(c));
        }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {}
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            if c == cid && c1.task is None && c0.task is Some {
                assert(v1.taken[c] == (c0.task.unwrap(), false));
            } else {
                assert(v0.taken_ok(c, v0.taken[c].0));
                if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
                else { assert(c0.task is None); }
            }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.taken.dom().contains(c) && v1.taken[c] == (v1.pool[i], true)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.taken.dom().contains(c) && v0.taken[c] == (v0.pool[i], true));
            // a pooled task's context has no task already: `cid`'s task is not taken now
            if c == cid { assert(c0.task is None); }
        }
    }

    /// A context dequeued (`release_latches`' / `on_read_finished`'s `dequeue_task_context`): it becomes a releasing
    /// command with none of its owned hashes released yet.
    pub proof fn lemma_inv_ctx_remove(v0: SchedView, v1: SchedView, cid: u64)
        requires
            v0.inv(), v0.slotted(cid),
            // the finishing thread holds the task (taken, not pooled): the command is not in the pool
            v0.taken.dom().contains(cid), v0.taken[cid].1 == false,
            // a dequeued command is queued nowhere beyond its owned prefix (its task was taken with all latches held, or
            // the pending hash was collected into the prefix before the finish)
            forall|m: int| v0.ctx_of(cid).lock.owned_count <= m < v0.ctx_of(cid).lock.hashes().len() ==>
                !v0.lat.queued(#[trigger] v0.ctx_of(cid).lock.hashes()[m], cid),
            !v0.woken.contains(cid),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].remove(cid)),
            v1.releasing == v0.releasing.insert(cid, (v0.ctx_of(cid).lock, 0int)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool, v1.woken == v0.woken,
            v1.issued == v0.issued, v1.taken == v0.taken.remove(cid),
        ensures
            v1.inv(), !v1.slotted(cid), v1.releasing.dom().contains(cid), v1.releasing[cid] == (v0.ctx_of(cid).lock, 0int),
            forall|c: u64| c != cid ==> #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        // not in the pool: a pooled task is flagged so
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != cid by {
            let c = v0.pool[i].spec_cid();
            assert(v0.taken[c] == (v0.pool[i], true));
        }
        assert forall|c: u64| c != cid implies #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            if s != idx { assert(v1.slots[s] == v0.slots[s]); }
            assert(v0.slots[s].contains_key(c));
            assert(v1.slots[s][c] == v0.slots[s][c]);
            assert(v0.ctx_ok(c, v0.slots[s][c]));
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] v1.slots[s]).dom().finite() by {
            if s == idx { assert(v1.slots[s].dom() =~= v0.slots[s].dom().remove(cid)); } else { assert(v1.slots[s] == v0.slots[s]); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& v1.pool[i].has_cmd()
            &&& cmd_covers(v1.pool[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(c != cid);
        }
        // the new releasing command: its owned prefix is fronted by it and collected (`lock_ok`); beyond it, queued
        // nowhere (the premise)
        assert forall|m: int| 0 <= m < c0.lock.owned_count implies v1.lat.owner(#[trigger] c0.lock.hashes()[m]) == Some(cid) && v1.lat.collected(c0.lock.hashes()[m]) by {}
        assert forall|m: int| (0 <= m < 0 || c0.lock.owned_count <= m < c0.lock.hashes().len()) implies !v1.lat.queued(#[trigger] c0.lock.hashes()[m], cid) by {}
        assert(v1.releasing_ok(cid, c0.lock, 0));
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            if c != cid { assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1)); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by {
            assert(v0.ready_ctx(c));
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            assert(v0.taken_ok(c, v0.taken[c].0));
            assert(c != cid);
            assert(v1.ctx_of(c) == v0.ctx_of(c));
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.taken.dom().contains(c) && v1.taken[c] == (v1.pool[i], true)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.taken.dom().contains(c) && v0.taken[c] == (v0.pool[i], true));
        }
    }

    /// A release step of a releasing command on its next owned hash (`Release { keep: None, wake }`): the invariant
    /// holds of the state after with the command's index advanced; the woken command, if any, was waiting on that
    /// hash behind the releaser and is ready now; the other contexts are untouched, the ready ones stay ready.
    pub proof fn lemma_inv_rel_step(v0: SchedView, v1: SchedView, st: SlotStep, lock: Lock, j: int)
        requires
            v0.inv(), v0.releasing.dom().contains(st.who), v0.releasing[st.who] == (lock, j), 0 <= j < lock.owned_count,
            st.h == lock.hashes()[j], st.kind is Release, step_keep(st.kind) is None,
            valid_step(st), st.s == v0.lat.slot_of(st.h), v0.lat.slots[st.s] == st.before,
            v1.lat.slots == v0.lat.slots.update(st.s, st.after), v1.lat.size == v0.lat.size, v1.lat.tok_id == v0.lat.tok_id,
            v1.slots == v0.slots, v1.id_alloc == v0.id_alloc, v1.pool == v0.pool,
            v1.releasing == v0.releasing.insert(st.who, (lock, j + 1)), v1.issued == v0.issued, v1.taken == v0.taken,
            // the woken command, if any, gets a wake-up token
            v1.woken == (match st.kind { StepKind::Release { keep, wake } => if wake is Some { v0.woken.insert(wake.unwrap()) } else { v0.woken }, _ => v0.woken }),
        ensures
            v1.inv(), v1.releasing.dom().contains(st.who), v1.releasing[st.who] == (lock, j + 1),
            forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != st.who && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
            match st.kind {
                StepKind::Release { keep, wake } => wake is Some ==> {
                    let w = wake.unwrap();
                    &&& w != st.who && v1.ready_ctx(w) && !v0.ready_ctx(w) && !v0.woken.contains(w)
                    &&& v0.ctx_of(w).lock.owned_count < v0.ctx_of(w).lock.hashes().len()
                    &&& v0.ctx_of(w).lock.hashes()[v0.ctx_of(w).lock.owned_count as int] == st.h
                },
                _ => true,
            },
    {
        lemma_slots_num();
        let cid = st.who;
        let h = st.h;
        assert(v0.releasing_ok(cid, lock, j));
        v0.lat.lemma_slot_of(h);
        lemma_step_view(v0.lat, v1.lat, st);
        let wake = match st.kind { StepKind::Release { keep, wake } => wake, _ => None };
        // the other contexts keep `ctx_ok` (a step by another command, no kept hash)
        assert forall|c: u64| #[trigger] v0.slotted(c) implies v1.ctx_ok(c, v1.ctx_of(c)) by {
            let ctx = v0.ctx_of(c);
            assert(v0.ctx_ok(c, ctx));
            assert(c != cid);
            lemma_step_keeps_others(v0.lat, v1.lat, st, ctx.lock, c);
            if ctx.parked { assert(v0.parked_ok(c, ctx)); assert(v1.parked_ok(c, ctx)); }
            else { assert(v0.unparked_ok(c, ctx)); assert(v1.unparked_ok(c, ctx)); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) implies v1.ready_ctx(c) by {
            let ctx = v0.ctx_of(c);
            let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
            if hp == h { assert(v0.lat.owner(h) == Some(cid)); }
        }
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            assert(v0.slotted(c));
            assert(v1.slots[s][c] == v1.ctx_of(c));
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& v1.pool[i].has_cmd()
            &&& cmd_covers(v1.pool[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {}
        // the releasing commands: this one advanced; the others' hashes are not `h` (fronted by them, not `cid`)
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            if c == cid {
                assert forall|m: int| j + 1 <= m < lock.owned_count implies v1.lat.owner(#[trigger] lock.hashes()[m]) == Some(cid) && v1.lat.collected(lock.hashes()[m]) by {
                    assert(h < lock.hashes()[m]);
                }
                assert forall|m: int| (0 <= m < j + 1 || lock.owned_count <= m < lock.hashes().len()) implies !v1.lat.queued(#[trigger] lock.hashes()[m], cid) by {
                    if m == j {
                        assert(v1.lat.queued(h, cid) == (v0.lat.queued(h, cid) && cid != cid));
                    } else {
                        assert(lock.hashes()[m] != h);
                    }
                }
            } else {
                let (l2, j2) = v0.releasing[c];
                assert(v0.releasing_ok(c, l2, j2));
                assert forall|m: int| j2 <= m < l2.owned_count implies v1.lat.owner(#[trigger] l2.hashes()[m]) == Some(c) && v1.lat.collected(l2.hashes()[m]) by {
                    if l2.hashes()[m] == h { assert(v0.lat.owner(h) == Some(c)); }
                }
                assert forall|m: int| (0 <= m < j2 || l2.owned_count <= m < l2.hashes().len()) implies !v1.lat.queued(#[trigger] l2.hashes()[m], c) by {
                    if l2.hashes()[m] == h { assert(v1.lat.queued(h, c) == (v0.lat.queued(h, c) && c != cid)); }
                }
            }
        }
        // the queue clause: no new entries
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            if h2 == h { assert(v0.lat.queued(h, c) && c != cid); } else { assert(v0.lat.queued(h2, c)); }
        }
        // the woken command: the new front of `h`, queued there before behind `cid`: slotted (a releasing command is
        // queued nowhere it does not own; `cid` owned `h`), waiting on `h` as its pending hash, ready now
        if wake is Some {
            let w = wake.unwrap();
            assert(v1.lat.owner(h) == Some(w));
            assert(v1.lat.queued(h, w));
            assert(v0.lat.queued(h, w) && w != cid);
            if v0.releasing.dom().contains(w) {
                let (lw, jw) = v0.releasing[w];
                assert(v0.releasing_ok(w, lw, jw));
                let m = choose|m: int| 0 <= m < lw.hashes().len() && lw.hashes()[m] == h;
                if jw <= m < lw.owned_count { assert(v0.lat.owner(h) == Some(w)); }
                else { assert(!v0.lat.queued(lw.hashes()[m], w)); }
                assert(false);
            }
            assert(v0.slotted(w) && v0.ctx_of(w).lock.hashes().contains(h));
            v0.lemma_queued_is_pending(w, h);
            assert(v1.ready_ctx(w));
            // not woken already: a woken command fronts its pending hash, which `cid` fronted
            if v0.woken.contains(w) { assert(v0.ready_ctx(w)); }
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by {
            if wake is Some && c == wake.unwrap() {} else { assert(v0.woken.contains(c)); assert(v0.ready_ctx(c)); }
        }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            assert(v0.taken_ok(c, v0.taken[c].0));
        }
    }

    /// A release finished (every owned hash released): the command leaves the releasing set; it is queued nowhere.
    pub proof fn lemma_inv_rel_done(v0: SchedView, v1: SchedView, cid: u64, lock: Lock)
        requires
            v0.inv(), v0.releasing.dom().contains(cid), v0.releasing[cid] == (lock, lock.owned_count as int),
            v1 == (SchedView { releasing: v0.releasing.remove(cid), ..v0 }),
        ensures v1.inv(), forall|h: u64| !(#[trigger] v1.lat.queued(h, cid)),
    {
        assert(v0.releasing_ok(cid, lock, lock.owned_count as int));
        assert forall|h: u64| !(#[trigger] v1.lat.queued(h, cid)) by {
            if v0.lat.queued(h, cid) {
                assert(lock.hashes().contains(h));
                let m = choose|m: int| 0 <= m < lock.hashes().len() && lock.hashes()[m] == h;
                assert(!v0.lat.queued(lock.hashes()[m], cid));
            }
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.releasing.dom().contains(c) && v1.releasing[c].0.hashes().contains(h2)) by {
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by { assert(v0.ready_ctx(c)); }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {}
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by { assert(v0.taken_ok(c, v0.taken[c].0)); }
    }

    /// A task pushed on the pool (`execute` → `SchedPool::enqueue`): its context slotted with the task taken and all
    /// latches held, not in the pool yet.
    pub proof fn lemma_inv_pool_push(v0: SchedView, v1: SchedView, task: Task)
        requires
            v0.inv(),
            v0.taken.dom().contains(task.spec_cid()), v0.taken[task.spec_cid()] == (task, false),
            v1 == (SchedView { pool: v0.pool.push(task), taken: v0.taken.insert(task.spec_cid(), (task, true)), ..v0 }),
        ensures v1.inv(),
    {
        lemma_slots_num();
        let p = v1.pool;
        let n = v0.pool.len() as int;
        let tc = task.spec_cid();
        assert(v0.taken_ok(tc, task));
        // not in the pool yet: a pooled task is flagged so
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != tc by {
            let c = v0.pool[i].spec_cid();
            assert(v0.taken[c] == (v0.pool[i], true));
        }
        assert(v0.slots[id_index_spec(tc)].contains_key(tc));
        assert(v0.ctx_ok(tc, v0.ctx_of(tc)));
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& p[i].has_cmd()
            &&& cmd_covers(p[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            if i < n { assert(p[i] == v0.pool[i]); } else { assert(p[i] == task); }
        }
        assert forall|i: int, i2: int| 0 <= i < p.len() && 0 <= i2 < p.len() && i != i2 implies
            (#[trigger] p[i]).spec_cid() != (#[trigger] p[i2]).spec_cid() by {
            if i < n && i2 < n { assert(p[i] == v0.pool[i] && p[i2] == v0.pool[i2]); }
            else if i < n { assert(p[i] == v0.pool[i] && p[i2] == task); }
            else { assert(p[i2] == v0.pool[i2] && p[i] == task); }
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
            // a releasing command is not slotted, a pooled task's is: the new task is not it
            assert(task.spec_cid() != c);
            assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).spec_cid() != c by {
                if i < n { assert(p[i] == v0.pool[i]); } else { assert(p[i] == task); }
            }
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by { assert(v0.ready_ctx(c)); }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {}
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by {
            if c == tc { assert(v1.taken[c].0 == task); } else { assert(v0.taken_ok(c, v0.taken[c].0)); }
        }
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            v1.taken.dom().contains(c) && v1.taken[c] == (p[i], true)
        } by {
            if i < n { assert(p[i] == v0.pool[i]); assert(v0.taken[p[i].spec_cid()] == (v0.pool[i], true)); assert(p[i].spec_cid() != tc); }
            else { assert(p[i] == task); }
        }
    }

    /// The pool's first task taken (`next_ready`): the invariant holds of the rest.
    pub proof fn lemma_inv_pool_pop(v0: SchedView, v1: SchedView)
        requires
            v0.inv(), v0.pool.len() > 0,
            v1 == (SchedView { pool: v0.pool.drop_first(), taken: v0.taken.insert(v0.pool[0].spec_cid(), (v0.pool[0], false)), ..v0 }),
        ensures
            v1.inv(),
            v0.taken.dom().contains(v0.pool[0].spec_cid()) && v0.taken[v0.pool[0].spec_cid()] == (v0.pool[0], true),
    {
        let p = v1.pool;
        let tc = v0.pool[0].spec_cid();
        assert(v0.taken[tc] == (v0.pool[0], true));
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            &&& v1.slotted(c)
            &&& v1.ctx_of(c).task is None
            &&& v1.ctx_of(c).lock.owned_count == v1.ctx_of(c).lock.hashes().len()
            &&& p[i].has_cmd()
            &&& cmd_covers(p[i].spec_cmd(), v1.ctx_of(c).lock)
        } by {
            assert(p[i] == v0.pool[i + 1]);
        }
        assert forall|i: int, i2: int| 0 <= i < p.len() && 0 <= i2 < p.len() && i != i2 implies
            (#[trigger] p[i]).spec_cid() != (#[trigger] p[i2]).spec_cid() by {
            assert(p[i] == v0.pool[i + 1] && p[i2] == v0.pool[i2 + 1]);
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
            assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).spec_cid() != c by {
                assert(p[i] == v0.pool[i + 1]);
            }
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by { assert(v0.ready_ctx(c)); }
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {}
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by { assert(v0.taken_ok(c, v0.taken[c].0)); }
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            v1.taken.dom().contains(c) && v1.taken[c] == (p[i], true)
        } by {
            assert(p[i] == v0.pool[i + 1]);
            assert(v0.taken[p[i].spec_cid()] == (v0.pool[i + 1], true));
            // the popped cid is not among the rest (distinct cids)
            assert(p[i].spec_cid() != tc);
        }
    }

    /// The allocator advanced (`gen_id`): the new cid is issued (unslotted, not releasing: every used cid is within
    /// the old allocator); the invariant holds.
    pub proof fn lemma_inv_alloc(v0: SchedView, v1: SchedView)
        requires
            v0.inv(), v0.id_alloc < v1.id_alloc,
            v1 == (SchedView { id_alloc: v1.id_alloc, issued: v0.issued.insert(v1.id_alloc), ..v0 }),
        ensures v1.inv(), !v0.issued.contains(v1.id_alloc),
    {
        lemma_slots_num();
        let new = v1.id_alloc;
        assert forall|c: u64| #[trigger] v1.issued.contains(c) implies !v1.slotted(c) && !v1.releasing.dom().contains(c) && c <= v1.id_alloc by {
            if c == new {
                if v0.slotted(c) { assert(v0.slots[id_index_spec(c)].contains_key(c)); assert(c <= v0.id_alloc); }
                if v0.releasing.dom().contains(c) { assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1)); }
            } else {
                assert(v0.issued.contains(c));
            }
        }
        assert forall|c: u64| #[trigger] v1.taken.dom().contains(c) implies v1.taken_ok(c, v1.taken[c].0) by { assert(v0.taken_ok(c, v0.taken[c].0)); }
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            assert(v0.ctx_ok(c, v0.slots[s][c]));
        }
        assert forall|c: u64| #[trigger] v1.releasing.dom().contains(c) implies v1.releasing_ok(c, v1.releasing[c].0, v1.releasing[c].1) by {
            assert(v0.releasing_ok(c, v0.releasing[c].0, v0.releasing[c].1));
        }
        assert forall|c: u64| #[trigger] v1.woken.contains(c) implies v1.ready_ctx(c) by { assert(v0.ready_ctx(c)); }
    }
}

} // verus!
