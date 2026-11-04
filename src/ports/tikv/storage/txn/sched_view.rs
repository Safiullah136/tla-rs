//! [T2-4b (b1)] The scheduler's fine-grained invariant: the state the concurrent scheduler's authorities read
//! (`SchedView`: every slot's contexts as views, the allocator, the latches' value `LView`, the pool's tasks, and
//! every live command's **state** — the one token per command its current holder carries), the invariant over it
//! (`inv`: the text of the sequential `sched_inv`, coupling.md §4.9, with each state's facts of its context), and its
//! preservation one step at a time — a latch step of one context (`clatch.rs`), a context inserted, changed or
//! removed under its slot, a pool push or pop, a release step, a release finished, the allocator advanced.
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

// the infinite-set and infinite-map lemmas are not in the verifier's default group (as `latch.rs`)
broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas, vstd::imap_lib::group_imap_union, vstd::imap_lib::group_imap_properties;

/// What the invariant reads of a context: its lock, its tokens (location and map), its task, the flags.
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

/// The state of a live command: what the one token per command (held by whoever acts on it, or deposited in the
/// invariant while nobody does) says of its context.
pub enum CmdState {
    /// Issued by the allocator, not yet slotted (the scheduling thread holds it).
    Issued,
    /// Slotted, unparked, its task in its context: acquiring its latches (the thread in `schedule_command` or
    /// `acquire_lock_on_wakeup` holds it), or between the acquire and the task's taking.
    Acquiring,
    /// Parked at its pending hash, behind the front (the token is deposited in the invariant: the release that
    /// makes it the front takes it and hands it on as `Woken`).
    Parked,
    /// At the front of its pending hash, its wake-up on the way (the wake-up loop holds it).
    Woken,
    /// Its task taken out of its context: in the pool (the first flag) or with the executing thread; owned by the
    /// executing thread (the second flag: its `try_own` succeeded, so the callback is its — the deadline event did
    /// not take it).
    Taken(Task, bool, Option<IMap<u64, HashSlice>>),
    /// Its effect written (`write_held` by the executing thread, which still holds the token): about to be finished.
    /// [PL-7] The flag: its callback already answered (a pipelined acquire's early reply, `early_response`).
    Done(Task, bool),
    /// Woken, its deadline passed, the pending hash collected into the owned prefix: about to be finished (the
    /// wake-up loop holds it).
    Finishing,
    /// Dequeued, its latches being released: the lock and the index of the next hash to release (the releasing
    /// thread holds it).
    Releasing(Lock, int),
}

/// The states of a slotted command.
pub open spec fn live_state(st: CmdState) -> bool {
    match st {
        CmdState::Issued => false,
        CmdState::Releasing(_, _) => false,
        _ => true,
    }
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
    /// Every live command's state (from its issue to the end of its release).
    pub cmd: IMap<u64, CmdState>,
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

    /// A releasing command: not slotted, within the allocator; its lock well formed; the owned hashes from the
    /// index on still fronted by it and collected; it is queued nowhere else.
    pub open spec fn releasing_ok(&self, cid: u64, lock: Lock, j: int) -> bool {
        &&& lock.wf() && 0 <= j <= lock.owned_count
        &&& !self.slotted(cid) && cid <= self.id_alloc
        &&& forall|m: int| j <= m < lock.owned_count ==> self.lat.owner(#[trigger] lock.hashes()[m]) == Some(cid) && self.lat.collected(lock.hashes()[m])
        &&& forall|m: int| (0 <= m < j || lock.owned_count <= m < lock.hashes().len()) ==> !self.lat.queued(#[trigger] lock.hashes()[m], cid)
    }

    /// A context at the front of its pending hash (a woken command).
    pub open spec fn ready_ctx(&self, c: u64) -> bool {
        &&& self.slotted(c)
        &&& self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len()
        &&& self.lat.owner(self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int]) == Some(c)
    }

    /// What a command's state says of it.
    pub open spec fn cmd_ok(&self, c: u64, st: CmdState) -> bool {
        match st {
            CmdState::Issued => !self.slotted(c) && c <= self.id_alloc,
            CmdState::Acquiring => self.slotted(c) && !self.ctx_of(c).parked && self.ctx_of(c).task is Some,
            CmdState::Parked => self.slotted(c) && self.ctx_of(c).parked && self.ctx_of(c).task is Some && !self.ready_ctx(c),
            CmdState::Woken => self.ready_ctx(c) && self.ctx_of(c).task is Some,
            CmdState::Taken(t, pooled, owned) => {
                &&& self.slotted(c) && self.ctx_of(c).task is None
                &&& t.spec_cid() == c && t.has_cmd() && cmd_covers(t.spec_cmd(), self.ctx_of(c).lock)
                &&& (owned is Some ==> self.ctx_of(c).owned && self.ctx_of(c).cb_some && self.ctx_of(c).toks == owned.unwrap())
            },
            CmdState::Done(t, replied) => {
                &&& self.slotted(c) && self.ctx_of(c).task is None
                &&& t.spec_cid() == c && t.has_cmd() && cmd_covers(t.spec_cmd(), self.ctx_of(c).lock)
                &&& self.ctx_of(c).owned && self.ctx_of(c).cb_some == !replied // [PL-7] the early reply took the callback
            },
            CmdState::Finishing => self.slotted(c) && !self.ctx_of(c).parked && self.ctx_of(c).task is Some,
            CmdState::Releasing(lock, j) => self.releasing_ok(c, lock, j),
        }
    }

    /// The invariant (coupling.md §4.9 `sched_inv`, every live command's state beside): the slots and the pool;
    /// every state's facts; every slotted command has a live state; a queue entry is a slotted command's on one of
    /// its lock's hashes, or a releasing command's; a pooled task's command is `Taken` and pooled.
    pub open spec fn inv(&self) -> bool {
        &&& self.slots_ok()
        &&& forall|c: u64| #[trigger] self.cmd.dom().contains(c) ==> self.cmd_ok(c, self.cmd[c])
        &&& forall|c: u64| #[trigger] self.slotted(c) ==> self.cmd.dom().contains(c) && live_state(self.cmd[c])
        &&& forall|h: u64, c: u64| #[trigger] self.lat.queued(h, c) ==>
            (self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h))
            || (self.cmd.dom().contains(c) && self.cmd[c] is Releasing && self.cmd[c]->Releasing_0.hashes().contains(h))
        &&& forall|i: int| 0 <= i < self.pool.len() ==> {
            let c = (#[trigger] self.pool[i]).spec_cid();
            self.cmd.dom().contains(c) && self.cmd[c] == CmdState::Taken(self.pool[i], true, None)
        }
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

    /// A context fronting its pending hash (woken) is parked and ready to acquire.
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

    /// A command queued at its pending hash behind the front is `Parked` (the other states exclude it).
    pub proof fn lemma_behind_is_parked(&self, c: u64, h: u64)
        requires
            self.inv(), self.lat.queued(h, c), self.lat.owner(h) != Some(c),
            self.slotted(c), self.ctx_of(c).lock.hashes().contains(h),
        ensures self.cmd.dom().contains(c), self.cmd[c] == CmdState::Parked,
    {
        lemma_slots_num();
        self.lemma_queued_is_pending(c, h);
        let ctx = self.ctx_of(c);
        assert(self.ctx_ok(c, ctx));
        assert(ctx.parked);
        assert(self.cmd.dom().contains(c) && live_state(self.cmd[c]));
        assert(self.cmd_ok(c, self.cmd[c]));
        match self.cmd[c] {
            CmdState::Woken => { assert(self.ready_ctx(c)); assert(false); },
            CmdState::Taken(t, p, o) => { assert(ctx.task is None); assert(false); },
            CmdState::Done(t, _) => { assert(ctx.task is None); assert(false); },
            _ => {},
        }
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
        requires self.inv(), self.cmd.dom().contains(cid), self.cmd[cid] == CmdState::Releasing(lock, j), j < lock.owned_count,
        ensures pre_facts(StepPre { s: self.lat.slot_of(lock.hashes()[j]), h: lock.hashes()[j], who: cid, kind: PreKind::Rel { next: None } },
            self.lat.slots[self.lat.slot_of(lock.hashes()[j])]),
    {
        assert(self.cmd_ok(cid, self.cmd[cid]));
        assert(self.releasing_ok(cid, lock, j));
        let h = lock.hashes()[j];
        assert(self.lat.owner(h) == Some(cid) && self.lat.collected(h));
    }

    // -----------------------------------------------------------------------------------------------
    // The steps
    // -----------------------------------------------------------------------------------------------

    /// The context after an acquire step: the lock advanced by one hash if the step owns it, the token of that hash
    /// added (its value the slot's), the parked flag as the kind says, the rest unchanged.
    pub open spec fn ctx_after_acq(c0: CtxView, st: SlotStep) -> CtxView {
        let owns = st.kind is Own || st.kind is Wake || st.kind is Collect;
        CtxView {
            lock: Lock { required_hashes: c0.lock.required_hashes, owned_count: (c0.lock.owned_count + (if owns { 1int } else { 0int })) as usize },
            toks: if owns { c0.toks.insert(st.h, st.before.toks@@[st.h]) } else { c0.toks },
            parked: st.kind is Park,
            ..c0
        }
    }

    /// The command's state after an acquire step: a park parks it, an own or a wake leaves it acquiring, a collect
    /// makes it finishing.
    pub open spec fn state_after_acq(st: SlotStep) -> CmdState {
        match st.kind {
            StepKind::Park => CmdState::Parked,
            StepKind::Collect => CmdState::Finishing,
            _ => CmdState::Acquiring,
        }
    }

    /// The command's state before an acquire step: acquiring (an own or a park), or woken (a wake or a collect).
    pub open spec fn state_before_acq(st: SlotStep) -> CmdState {
        match st.kind {
            StepKind::Wake | StepKind::Collect => CmdState::Woken,
            _ => CmdState::Acquiring,
        }
    }

    /// A latch step of a slotted context at its pending hash (`acquire`'s `Own` / `Wake` / `Park`, or
    /// `collect_pending`'s `Collect`): the invariant holds of the state after, with the stepping context advanced
    /// as `ctx_after_acq` says and its state as `state_after_acq` says; the other contexts are untouched and the
    /// ready ones stay ready.
    pub proof fn lemma_inv_acq_step(v0: SchedView, v1: SchedView, st: SlotStep)
        requires
            v0.inv(), v0.slotted(st.who),
            v0.cmd.dom().contains(st.who), v0.cmd[st.who] == Self::state_before_acq(st),
            v0.ctx_of(st.who).lock.owned_count < v0.ctx_of(st.who).lock.hashes().len(),
            v0.ctx_of(st.who).lock.hashes().len() <= usize::MAX, // a `Vec`'s length (the caller reads it)
            st.h == v0.ctx_of(st.who).lock.hashes()[v0.ctx_of(st.who).lock.owned_count as int],
            st.kind is Own || st.kind is Wake || st.kind is Park || st.kind is Collect,
            valid_step(st), st.s == v0.lat.slot_of(st.h), v0.lat.slots[st.s] == st.before,
            v1.lat.slots == v0.lat.slots.update(st.s, st.after), v1.lat.size == v0.lat.size, v1.lat.tok_id == v0.lat.tok_id,
            v1.slots == v0.slots.update(id_index_spec(st.who), v0.slots[id_index_spec(st.who)].insert(st.who, Self::ctx_after_acq(v0.ctx_of(st.who), st))),
            v1.id_alloc == v0.id_alloc, v1.pool == v0.pool,
            v1.cmd == v0.cmd.insert(st.who, Self::state_after_acq(st)),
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
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        // ready: acquiring (unparked) or woken (fronting its pending hash)
        if st.kind is Wake || st.kind is Collect {
            v0.lemma_ready_of_woken(cid);
        } else {
            v0.lemma_ready_of_unparked(cid);
        }
        assert(v0.lat.lock_ready(c0.lock, cid));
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
        // the other commands not ready before stay not ready (a parked command stays behind its front)
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) && !v0.ready_ctx(c) implies !v1.ready_ctx(c) by {
            let ctx = v0.ctx_of(c);
            let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
            if ctx.lock.owned_count < ctx.lock.hashes().len() && hp == h {
                // the front of `h` moves only to `cid` (an own) and stays otherwise
                match st.kind {
                    StepKind::Own => { assert(v1.lat.owner(h) == Some(cid)); },
                    _ => { assert(v1.lat.owner(h) == v0.lat.owner(h)); },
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
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.ctx_of(c).task is None);
            assert(c != cid);
        }
        // the states: this command's as the step says; the others' facts kept
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == cid {
                match st.kind {
                    StepKind::Park => { assert(v1.lat.owner(h) != Some(cid)); },
                    _ => {},
                }
            } else {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => {
                        assert(v0.releasing_ok(c, lock, j));
                        assert forall|m: int| j <= m < lock.owned_count implies v1.lat.owner(#[trigger] lock.hashes()[m]) == Some(c) && v1.lat.collected(lock.hashes()[m]) by {
                            if lock.hashes()[m] == h { assert(v0.lat.owner(h) == Some(c)); }
                        }
                        assert forall|m: int| (0 <= m < j || lock.owned_count <= m < lock.hashes().len()) implies !v1.lat.queued(#[trigger] lock.hashes()[m], c) by {
                            if lock.hashes()[m] == h { assert(!v0.lat.queued(h, c)); }
                        }
                    },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            if c == cid { assert(v1.cmd[c] == Self::state_after_acq(st)); } else { assert(v0.slotted(c)); assert(v1.cmd[c] == v0.cmd[c]); }
        }
        // the queue clause: the new entries are `cid`'s, on `h`, one of its lock's hashes
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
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

    /// A fresh context inserted (`schedule_command`): an issued cid; its lock fresh (nothing owned), its tokens
    /// empty, its task its own command covered by the lock. The command becomes acquiring.
    pub proof fn lemma_inv_ctx_insert(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.cmd.dom().contains(cid), v0.cmd[cid] == CmdState::Issued,
            c1.lock.wf(), c1.lock.owned_count == 0, c1.toks_id == v0.lat.tok_id, c1.toks.dom() == ISet::<u64>::empty(),
            c1.task is Some, c1.task.unwrap().spec_cid() == cid, c1.task.unwrap().has_cmd(), cmd_covers(c1.task.unwrap().spec_cmd(), c1.lock),
            c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none, !c1.parked,
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
            v1.cmd == v0.cmd.insert(cid, CmdState::Acquiring),
        ensures
            v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
            forall|c: u64| c != cid ==> #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        // an issued cid: unslotted, so queued nowhere and not in the pool
        assert(v0.cmd_ok(cid, CmdState::Issued));
        assert(!v0.slotted(cid) && cid <= v0.id_alloc);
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
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c != cid {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            if c == cid { assert(v1.cmd[c] == CmdState::Acquiring); } else { assert(v0.slotted(c)); assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            assert(c != cid);
        }
    }

    /// A slotted context changed without touching its lock or tokens (`on_schedule`: the task taken, the command
    /// `Taken`; `try_own`; the host's deadline event: the callback taken): the invariant holds of the state after.
    pub proof fn lemma_inv_ctx_update(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid),
            c1.lock == v0.ctx_of(cid).lock, c1.toks == v0.ctx_of(cid).toks, c1.toks_id == v0.ctx_of(cid).toks_id,
            c1.parked == v0.ctx_of(cid).parked,
            c1.owned == v0.ctx_of(cid).owned, c1.cb_some == v0.ctx_of(cid).cb_some,
            c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none,
            c1.task is None ==> c1.lock.owned_count == c1.lock.hashes().len(),
            // the task stays, or is taken by the acquiring thread (then the command is `Taken`, not pooled, not owned)
            c1.task is Some ==> c1.task == v0.ctx_of(cid).task,
            (c1.task is None && v0.ctx_of(cid).task is Some) ==> v0.cmd[cid] == CmdState::Acquiring,
            v1.cmd == (if c1.task is None && v0.ctx_of(cid).task is Some { v0.cmd.insert(cid, CmdState::Taken(v0.ctx_of(cid).task.unwrap(), false, None)) } else { v0.cmd }),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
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
        let took = c1.task is None && c0.task is Some;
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
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd.dom().contains(c) && v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            // a pooled task's context has no task already: `cid`'s task is not taken now
            if c == cid { assert(c0.task is None); }
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == cid && took {
                assert(v1.cmd[c] == CmdState::Taken(c0.task.unwrap(), false, None));
            } else {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c == cid && took { assert(v1.cmd[c] == CmdState::Taken(c0.task.unwrap(), false, None)); }
            else { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|c: u64| #[trigger] v0.ready_ctx(c) implies v1.ready_ctx(c) by {
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
    }

    /// The executing thread owns its command's context (`try_own`, the context not owned yet): the token's owned
    /// flag set; the callback stays, the thread's.
    pub proof fn lemma_inv_ctx_own(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid),
            v0.cmd.dom().contains(cid), v0.cmd[cid] is Taken, !v0.cmd[cid]->Taken_1, v0.cmd[cid]->Taken_2 is None,
            !v0.ctx_of(cid).owned,
            c1 == (CtxView { owned: true, ..v0.ctx_of(cid) }),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.cmd == v0.cmd.insert(cid, CmdState::Taken(v0.cmd[cid]->Taken_0, false, Some(v0.ctx_of(cid).toks))),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
        ensures v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1, c1.cb_some,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(c0.cb_some);
        let t = v0.cmd[cid]->Taken_0;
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
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        // the pool: `cid` is not in it (its token is not pooled)
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == cid {
                assert(v1.cmd[c] == CmdState::Taken(t, false, Some(c0.toks)));
            } else {
                assert(v1.cmd[c] == v0.cmd[c]);
                assert(v0.cmd_ok(c, v0.cmd[c]));
                if v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c != cid { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
            if !v0.slotted(c) { assert(c != cid); assert(v1.cmd[c] == v0.cmd[c]); }
        }
    }

    /// The executing thread's effect (`write_held` under its latches): its context's tokens re-valued at the new
    /// view (the same hashes), the token's record with them; nothing else of the scheduler changes.
    pub proof fn lemma_inv_ctx_effect(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid),
            v0.cmd.dom().contains(cid), v0.cmd[cid] is Taken, !v0.cmd[cid]->Taken_1, v0.cmd[cid]->Taken_2 is Some,
            c1 == (CtxView { toks: c1.toks, ..v0.ctx_of(cid) }), c1.toks.dom() == v0.ctx_of(cid).toks.dom(),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.cmd == v0.cmd.insert(cid, CmdState::Done(v0.cmd[cid]->Taken_0, false)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
        ensures v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        let t = v0.cmd[cid]->Taken_0;
        assert forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert(v1.holds(c1));
        assert(v1.unparked_ok(cid, c1) == v0.unparked_ok(cid, c0));
        assert(v1.parked_ok(cid, c1) == v0.parked_ok(cid, c0));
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
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == cid {
                assert(v1.cmd[c] == CmdState::Done(t, false));
            } else {
                assert(v1.cmd[c] == v0.cmd[c]);
                assert(v0.cmd_ok(c, v0.cmd[c]));
                if v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c != cid { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
            if !v0.slotted(c) { assert(c != cid); assert(v1.cmd[c] == v0.cmd[c]); }
        }
    }

    /// [PL-7] A pipelined acquire's early reply (`early_response`, after its effect): the executing thread, holding the
    /// `Done` token, takes the callback out of its context; the token records the reply.
    pub proof fn lemma_inv_ctx_reply(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid),
            v0.cmd.dom().contains(cid), v0.cmd[cid] is Done, !v0.cmd[cid]->Done_1,
            c1 == (CtxView { cb_some: false, ..v0.ctx_of(cid) }),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.cmd == v0.cmd.insert(cid, CmdState::Done(v0.cmd[cid]->Done_0, true)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
        ensures v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        let t = v0.cmd[cid]->Done_0;
        assert forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        }
        assert(v1.holds(c1));
        assert(v1.unparked_ok(cid, c1) == v0.unparked_ok(cid, c0));
        assert(v1.parked_ok(cid, c1) == v0.parked_ok(cid, c0));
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
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            assert(c != cid);
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == cid {
                assert(v1.cmd[c] == CmdState::Done(t, true));
            } else {
                assert(v1.cmd[c] == v0.cmd[c]);
                assert(v0.cmd_ok(c, v0.cmd[c]));
                if v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c != cid { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
            if !v0.slotted(c) { assert(c != cid); assert(v1.cmd[c] == v0.cmd[c]); }
        }
    }

    /// The host's deadline event on a slotted context not owned yet (`try_own_and_take_cb`): owned, its callback
    /// taken; no token (the thread acts on a context it does not hold the token of) — a context whose token says
    /// owned by its executor is owned already, so the event changes nothing there.
    pub proof fn lemma_inv_ctx_deadline(v0: SchedView, v1: SchedView, cid: u64, c1: CtxView)
        requires
            v0.inv(), v0.slotted(cid), !v0.ctx_of(cid).owned,
            c1 == (CtxView { owned: true, cb_some: false, ..v0.ctx_of(cid) }),
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].insert(cid, c1)),
            v1.cmd == v0.cmd, v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
        ensures v1.inv(), v1.slotted(cid), v1.ctx_of(cid) == c1,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        // the token of `cid` does not say owned (that would make the context owned)
        assert(v0.cmd.dom().contains(cid) && live_state(v0.cmd[cid]));
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        match v0.cmd[cid] {
            CmdState::Taken(t, p, o) => { assert(o is None); },
            _ => {},
        }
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
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            assert(v0.cmd_ok(c, v0.cmd[c]));
            if c != cid { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
            match v0.cmd[c] {
                CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                _ => {},
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
    }

    /// A context dequeued (`release_latches`' / `on_read_finished`'s `dequeue_task_context`) by the thread holding
    /// its token — the task's (`Taken`, not pooled) or the finishing one: the command becomes releasing with none
    /// of its owned hashes released yet.
    pub proof fn lemma_inv_ctx_remove(v0: SchedView, v1: SchedView, cid: u64)
        requires
            v0.inv(), v0.slotted(cid),
            v0.cmd.dom().contains(cid),
            (v0.cmd[cid] is Taken && !v0.cmd[cid]->Taken_1) || v0.cmd[cid] is Done || v0.cmd[cid] is Finishing,
            v1.slots == v0.slots.update(id_index_spec(cid), v0.slots[id_index_spec(cid)].remove(cid)),
            v1.cmd == v0.cmd.insert(cid, CmdState::Releasing(v0.ctx_of(cid).lock, 0int)),
            v1.id_alloc == v0.id_alloc, v1.lat == v0.lat, v1.pool == v0.pool,
        ensures
            v1.inv(), !v1.slotted(cid),
            forall|c: u64| c != cid ==> #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
            !v0.ctx_of(cid).parked, v0.ctx_of(cid).lock.wf(),
            v0.cmd[cid] is Taken && v0.cmd[cid]->Taken_2 is Some ==> v0.ctx_of(cid).owned && v0.ctx_of(cid).cb_some,
            v0.cmd[cid] is Done ==> v0.ctx_of(cid).owned && v0.ctx_of(cid).cb_some == !v0.cmd[cid]->Done_1, // [PL-7]
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c0 = v0.ctx_of(cid);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        // not in the pool: a pooled task's command is `Taken` and pooled
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != cid by {
            let c = v0.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
        }
        // unparked: a taken task's context has all its latches (so cannot be parked), a finishing one is unparked
        assert(!c0.parked) by {
            if c0.parked { assert(v0.parked_ok(cid, c0)); }
        }
        // queued nowhere beyond its owned prefix
        assert(v0.unparked_ok(cid, c0));
        assert forall|m: int| c0.lock.owned_count <= m < c0.lock.hashes().len() implies !v0.lat.queued(#[trigger] c0.lock.hashes()[m], cid) by {}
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
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            assert(c != cid);
        }
        // the new releasing command: its owned prefix is fronted by it and collected (`lock_ok`); beyond it, queued
        // nowhere
        assert forall|m: int| 0 <= m < c0.lock.owned_count implies v1.lat.owner(#[trigger] c0.lock.hashes()[m]) == Some(cid) && v1.lat.collected(c0.lock.hashes()[m]) by {}
        assert forall|m: int| (0 <= m < 0 || c0.lock.owned_count <= m < c0.lock.hashes().len()) implies !v1.lat.queued(#[trigger] c0.lock.hashes()[m], cid) by {}
        assert(v1.releasing_ok(cid, c0.lock, 0));
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c != cid {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(lock, j) => { assert(v0.releasing_ok(c, lock, j)); },
                    _ => { assert(v1.ctx_of(c) == v0.ctx_of(c)); },
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(c != cid);
            assert(v0.slotted(c));
            assert(v1.cmd[c] == v0.cmd[c]);
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if c != cid && v0.slotted(c) { assert(v1.ctx_of(c) == v0.ctx_of(c)); }
        }
    }

    /// A release step of a releasing command on its next owned hash (`Release { keep: None, wake }`): the invariant
    /// holds of the state after with the command's index advanced; the woken command, if any, was parked on that
    /// hash behind the releaser (its state `Parked`) and is `Woken` now; the other contexts are untouched, the
    /// ready ones stay ready.
    pub proof fn lemma_inv_rel_step(v0: SchedView, v1: SchedView, st: SlotStep, lock: Lock, j: int)
        requires
            v0.inv(), v0.cmd.dom().contains(st.who), v0.cmd[st.who] == CmdState::Releasing(lock, j), 0 <= j < lock.owned_count,
            st.h == lock.hashes()[j], st.kind is Release, step_keep(st.kind) is None,
            valid_step(st), st.s == v0.lat.slot_of(st.h), v0.lat.slots[st.s] == st.before,
            v1.lat.slots == v0.lat.slots.update(st.s, st.after), v1.lat.size == v0.lat.size, v1.lat.tok_id == v0.lat.tok_id,
            v1.slots == v0.slots, v1.id_alloc == v0.id_alloc, v1.pool == v0.pool,
            // the command's index advances; the woken command, if any, becomes `Woken`
            v1.cmd == (match st.kind {
                StepKind::Release { keep, wake } => {
                    let c1 = v0.cmd.insert(st.who, CmdState::Releasing(lock, j + 1));
                    if wake is Some { c1.insert(wake.unwrap(), CmdState::Woken) } else { c1 }
                },
                _ => v0.cmd,
            }),
        ensures
            v1.inv(), v1.cmd.dom().contains(st.who), v1.cmd[st.who] == CmdState::Releasing(lock, j + 1),
            forall|c: u64| #[trigger] v1.slotted(c) == v0.slotted(c),
            forall|c: u64| #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
            forall|c: u64| c != st.who && #[trigger] v0.ready_ctx(c) ==> v1.ready_ctx(c),
            match st.kind {
                StepKind::Release { keep, wake } => wake is Some ==> {
                    let w = wake.unwrap();
                    &&& w != st.who && v1.ready_ctx(w) && !v0.ready_ctx(w)
                    &&& v0.cmd.dom().contains(w) && v0.cmd[w] == CmdState::Parked
                    &&& v0.ctx_of(w).lock.owned_count < v0.ctx_of(w).lock.hashes().len()
                    &&& v0.ctx_of(w).lock.hashes()[v0.ctx_of(w).lock.owned_count as int] == st.h
                },
                _ => true,
            },
    {
        lemma_slots_num();
        let cid = st.who;
        let h = st.h;
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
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
        // the woken command: the new front of `h`, queued there before behind `cid`: slotted (a releasing command is
        // queued nowhere it does not own; `cid` owned `h`), parked on `h` as its pending hash, ready now
        if wake is Some {
            let w = wake.unwrap();
            assert(v1.lat.owner(h) == Some(w));
            assert(v1.lat.queued(h, w));
            assert(v0.lat.queued(h, w) && w != cid);
            if !v0.slotted(w) {
                assert(v0.cmd.dom().contains(w) && v0.cmd[w] is Releasing);
                let (lw, jw) = (v0.cmd[w]->Releasing_0, v0.cmd[w]->Releasing_1);
                assert(v0.cmd_ok(w, v0.cmd[w]));
                assert(v0.releasing_ok(w, lw, jw));
                let m = choose|m: int| 0 <= m < lw.hashes().len() && lw.hashes()[m] == h;
                if jw <= m < lw.owned_count { assert(v0.lat.owner(h) == Some(w)); }
                else { assert(!v0.lat.queued(lw.hashes()[m], w)); }
                assert(false);
            }
            assert(v0.slotted(w) && v0.ctx_of(w).lock.hashes().contains(h));
            v0.lemma_behind_is_parked(w, h);
            v0.lemma_queued_is_pending(w, h);
            assert(v1.ready_ctx(w));
        }
        // the pool's commands: `Taken`, not the releaser's nor the woken one
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
        }
        // the states: the releaser advanced; the woken one `Woken`; the others' facts kept (their hashes are not
        // `h`: a releasing command's are fronted by it; a parked command stays behind unless it is the woken one)
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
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
            } else if wake is Some && c == wake.unwrap() {
            } else {
                assert(v0.cmd.dom().contains(c) && v1.cmd[c] == v0.cmd[c]);
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(l2, j2) => {
                        assert(v0.releasing_ok(c, l2, j2));
                        assert forall|m: int| j2 <= m < l2.owned_count implies v1.lat.owner(#[trigger] l2.hashes()[m]) == Some(c) && v1.lat.collected(l2.hashes()[m]) by {
                            if l2.hashes()[m] == h { assert(v0.lat.owner(h) == Some(c)); }
                        }
                        assert forall|m: int| (0 <= m < j2 || l2.owned_count <= m < l2.hashes().len()) implies !v1.lat.queued(#[trigger] l2.hashes()[m], c) by {
                            if l2.hashes()[m] == h { assert(v1.lat.queued(h, c) == (v0.lat.queued(h, c) && c != cid)); }
                        }
                    },
                    CmdState::Parked => {
                        // not the woken one: its pending hash is `h` only if it stays behind the new front
                        let ctx = v0.ctx_of(c);
                        let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
                        if hp == h {
                            assert(v1.lat.owner(h) == wake);
                            assert(v1.lat.owner(h) != Some(c));
                        }
                    },
                    CmdState::Woken => {
                        let ctx = v0.ctx_of(c);
                        let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
                        if hp == h { assert(v0.lat.owner(h) == Some(c)); }
                    },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            assert(c != cid);
            if wake is Some && c == wake.unwrap() { assert(v1.cmd[c] == CmdState::Woken); }
            else { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        // the queue clause: no new entries
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if h2 == h { assert(v0.lat.queued(h, c) && c != cid); } else { assert(v0.lat.queued(h2, c)); }
            if !v0.slotted(c) {
                assert(v0.cmd.dom().contains(c) && v0.cmd[c] is Releasing);
                assert(c != cid ==> v1.cmd[c] == v0.cmd[c]);
            }
        }
    }

    /// A release finished (every owned hash released): the command's state goes; it is queued nowhere.
    pub proof fn lemma_inv_rel_done(v0: SchedView, v1: SchedView, cid: u64, lock: Lock)
        requires
            v0.inv(), v0.cmd.dom().contains(cid), v0.cmd[cid] == CmdState::Releasing(lock, lock.owned_count as int),
            v1 == (SchedView { cmd: v0.cmd.remove(cid), ..v0 }),
        ensures v1.inv(), forall|h: u64| !(#[trigger] v1.lat.queued(h, cid)),
    {
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(v0.releasing_ok(cid, lock, lock.owned_count as int));
        assert forall|h: u64| !(#[trigger] v1.lat.queued(h, cid)) by {
            if v0.lat.queued(h, cid) {
                assert(lock.hashes().contains(h));
                let m = choose|m: int| 0 <= m < lock.hashes().len() && lock.hashes()[m] == h;
                assert(!v0.lat.queued(lock.hashes()[m], cid));
            }
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            assert(v0.cmd_ok(c, v0.cmd[c]));
            match v0.cmd[c] {
                CmdState::Releasing(l2, j2) => { assert(v0.releasing_ok(c, l2, j2)); },
                _ => {},
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            assert(c != cid);
            assert(v1.cmd[c] == v0.cmd[c]);
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            assert(c != cid);
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
        }
    }

    /// A task pushed on the pool (`execute` → `SchedPool::enqueue`): its command `Taken`, not pooled; pooled after.
    pub proof fn lemma_inv_pool_push(v0: SchedView, v1: SchedView, task: Task)
        requires
            v0.inv(),
            v0.cmd.dom().contains(task.spec_cid()), v0.cmd[task.spec_cid()] == CmdState::Taken(task, false, None),
            v1 == (SchedView { pool: v0.pool.push(task), cmd: v0.cmd.insert(task.spec_cid(), CmdState::Taken(task, true, None)), ..v0 }),
        ensures v1.inv(), forall|i: int| 0 <= i < v0.pool.len() ==> (#[trigger] v0.pool[i]).spec_cid() != task.spec_cid(),
    {
        lemma_slots_num();
        let p = v1.pool;
        let n = v0.pool.len() as int;
        let tc = task.spec_cid();
        assert(v0.cmd_ok(tc, v0.cmd[tc]));
        // not in the pool yet: a pooled task's command is pooled
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != tc by {
            let c = v0.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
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
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c != tc {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(l2, j2) => { assert(v0.releasing_ok(c, l2, j2)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c == tc { assert(v1.cmd[c] == CmdState::Taken(task, true, None)); } else { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(p[i], true, None)
        } by {
            if i < n { assert(p[i] == v0.pool[i]); assert(v0.cmd[p[i].spec_cid()] == CmdState::Taken(v0.pool[i], true, None)); assert(p[i].spec_cid() != tc); }
            else { assert(p[i] == task); }
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if !v0.slotted(c) { assert(c != tc); }
        }
    }

    /// The pool's first task taken (`next_ready`): its command `Taken`, not pooled.
    pub proof fn lemma_inv_pool_pop(v0: SchedView, v1: SchedView)
        requires
            v0.inv(), v0.pool.len() > 0,
            v1 == (SchedView { pool: v0.pool.drop_first(), cmd: v0.cmd.insert(v0.pool[0].spec_cid(), CmdState::Taken(v0.pool[0], false, None)), ..v0 }),
        ensures
            v1.inv(),
            v0.cmd.dom().contains(v0.pool[0].spec_cid()) && v0.cmd[v0.pool[0].spec_cid()] == CmdState::Taken(v0.pool[0], true, None),
    {
        let p = v1.pool;
        let tc = v0.pool[0].spec_cid();
        assert(v0.cmd[tc] == CmdState::Taken(v0.pool[0], true, None));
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
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            assert(v0.cmd_ok(c, v0.cmd[c]));
            match v0.cmd[c] {
                CmdState::Releasing(l2, j2) => { assert(v0.releasing_ok(c, l2, j2)); },
                _ => {},
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            if c == tc { assert(v1.cmd[c] == CmdState::Taken(v0.pool[0], false, None)); } else { assert(v1.cmd[c] == v0.cmd[c]); }
        }
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(p[i], true, None)
        } by {
            assert(p[i] == v0.pool[i + 1]);
            assert(v0.cmd[p[i].spec_cid()] == CmdState::Taken(v0.pool[i + 1], true, None));
            // the popped cid is not among the rest (distinct cids)
            assert(p[i].spec_cid() != tc);
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if !v0.slotted(c) { assert(c != tc); }
        }
    }

    /// The allocator advanced (`gen_id`): the new cid is issued (unslotted, no state yet: every used cid is within
    /// the old allocator); the invariant holds.
    pub proof fn lemma_inv_alloc(v0: SchedView, v1: SchedView)
        requires
            v0.inv(), v0.id_alloc < v1.id_alloc,
            v1 == (SchedView { id_alloc: v1.id_alloc, cmd: v0.cmd.insert(v1.id_alloc, CmdState::Issued), ..v0 }),
        ensures v1.inv(), !v0.cmd.dom().contains(v1.id_alloc),
    {
        lemma_slots_num();
        let new = v1.id_alloc;
        // the new cid has no state: a slotted or releasing command is within the old allocator, an issued one too
        if v0.cmd.dom().contains(new) {
            assert(v0.cmd_ok(new, v0.cmd[new]));
            match v0.cmd[new] {
                CmdState::Issued => {},
                CmdState::Releasing(l2, j2) => { assert(v0.releasing_ok(new, l2, j2)); },
                _ => { assert(v0.slotted(new)); assert(v0.slots[id_index_spec(new)].contains_key(new)); },
            }
            assert(false);
        }
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v1.slots[s].contains_key(c) implies
            s == id_index_spec(c) && v1.ctx_ok(c, v1.slots[s][c]) && c <= v1.id_alloc by {
            assert(v0.ctx_ok(c, v0.slots[s][c]));
        }
        assert forall|c: u64| #[trigger] v1.cmd.dom().contains(c) implies v1.cmd_ok(c, v1.cmd[c]) by {
            if c == new {
                if v0.slotted(c) { assert(v0.slots[id_index_spec(c)].contains_key(c)); assert(c <= v0.id_alloc); }
            } else {
                assert(v0.cmd_ok(c, v0.cmd[c]));
                match v0.cmd[c] {
                    CmdState::Releasing(l2, j2) => { assert(v0.releasing_ok(c, l2, j2)); },
                    _ => {},
                }
            }
        }
        assert forall|c: u64| #[trigger] v1.slotted(c) implies v1.cmd.dom().contains(c) && live_state(v1.cmd[c]) by {
            assert(v0.slotted(c));
            assert(c != new);
            assert(v1.cmd[c] == v0.cmd[c]);
        }
        assert forall|h2: u64, c: u64| #[trigger] v1.lat.queued(h2, c) implies
            (v1.slotted(c) && v1.ctx_of(c).lock.hashes().contains(h2))
            || (v1.cmd.dom().contains(c) && v1.cmd[c] is Releasing && v1.cmd[c]->Releasing_0.hashes().contains(h2)) by {
            if !v0.slotted(c) { assert(c != new); }
        }
        assert forall|i: int| 0 <= i < v1.pool.len() implies {
            let c = (#[trigger] v1.pool[i]).spec_cid();
            v1.cmd.dom().contains(c) && v1.cmd[c] == CmdState::Taken(v1.pool[i], true, None)
        } by {
            let c = v1.pool[i].spec_cid();
            assert(v0.cmd[c] == CmdState::Taken(v0.pool[i], true, None));
            assert(c != new);
        }
    }
}

} // verus!
