//! [T2-4b (b2)] The scheduler as the latches' client. The authorities of the fine-grained state (`SchedGhost`: one
//! per latch slot and per task slot, the allocator's, the pool's, the releasing and the woken commands') live in an
//! atomic invariant (`SchedInv`) whose predicate is `SchedView::inv` of their value; a thread's critical section
//! holds the slot halves (`clatch.rs`'s `SlotCell`, the task slot's cell) and the tokens of its own command, opens
//! the invariant for an instant, moves the authorities with the halves, and closes it with `sched_view.rs`'s step
//! lemma. `AcqClient` is the client of an `acquire` / `collect_pending` call (the thread holds the command's task
//! slot; a wake-up carries the woken token). Record: docs/ghost-log/tikv/coupling.md §4.13.

use vstd::prelude::*;
use vstd::invariant::{AtomicInvariant, InvariantPredicate, OpenInvariantCredit};
use vstd::open_atomic_invariant_in_proof;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::imap::{GhostIMapAuth, GhostIPointsTo};
use vstd::resource::Loc;
use super::latch::{Latch, LView, Lock};
use super::clatch::{CLatches, LatchClient, SlotStep, StepKind, StepPre, PreKind, valid_step, pre_facts, kind_in_mode, step_wake, acq_steps, acq_step_ok, toks_of_steps};
use super::latch::hash_set;
use crate::ports::tikv::surface::views::HashSlice;
use vstd::imap::IMap;
use super::sched_view::{CtxView, SchedView};
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num, cmd_covers};
use vstd::iset::ISet;
use super::task::Task;

verus! {

/// The invariant's constant: where the authorities live.
pub ghost struct SchedK {
    pub size: usize,
    pub tok_id: Loc,
    pub lat_ids: Seq<Loc>,
    pub slot_ids: Seq<Loc>,
    pub alloc_id: Loc,
    pub pool_id: Loc,
    pub rel_id: Loc,
    pub woken_id: Loc,
    pub issued_id: Loc,
    pub taken_id: Loc,
}

/// The authorities: the invariant's content.
pub tracked struct SchedGhost {
    pub lat: Map<int, GhostVarAuth<Latch>>,
    pub slots: Map<int, GhostVarAuth<Map<u64, CtxView>>>,
    pub alloc: GhostVarAuth<u64>,
    pub pool: GhostVarAuth<Seq<Task>>,
    pub releasing: GhostIMapAuth<u64, (Lock, int)>,
    pub woken: GhostIMapAuth<u64, ()>,
    pub issued: GhostIMapAuth<u64, ()>,
    pub taken: GhostIMapAuth<u64, (Task, bool)>,
}

impl SchedGhost {
    /// The authorities are the constant's.
    pub open spec fn wf(&self, k: SchedK) -> bool {
        &&& k.lat_ids.len() == k.size && k.slot_ids.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < k.size ==> #[trigger] self.lat.dom().contains(s)
        &&& forall|s: int| 0 <= s < k.size ==> (#[trigger] self.lat[s]).id() == k.lat_ids[s]
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> #[trigger] self.slots.dom().contains(s)
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.slots[s]).id() == k.slot_ids[s]
        &&& self.alloc.id() == k.alloc_id
        &&& self.pool.id() == k.pool_id
        &&& self.releasing.id() == k.rel_id
        &&& self.woken.id() == k.woken_id
        &&& self.issued.id() == k.issued_id
        &&& self.taken.id() == k.taken_id
    }

    /// The value the authorities read.
    pub open spec fn view(&self, k: SchedK) -> SchedView {
        SchedView {
            slots: Seq::new(TASKS_SLOTS_NUM as nat, |s: int| self.slots[s]@),
            id_alloc: self.alloc@,
            lat: LView { slots: Seq::new(k.size as nat, |s: int| self.lat[s]@), size: k.size, tok_id: k.tok_id },
            pool: self.pool@,
            releasing: self.releasing@,
            woken: self.woken@.dom(),
            issued: self.issued@.dom(),
            taken: self.taken@,
        }
    }
}

/// The invariant's predicate: the authorities are the constant's and their value satisfies the fine invariant.
pub struct FinePred;

impl InvariantPredicate<SchedK, SchedGhost> for FinePred {
    open spec fn inv(k: SchedK, g: SchedGhost) -> bool {
        &&& g.wf(k)
        &&& g.view(k).inv()
    }
}

pub type SchedInv = AtomicInvariant<SchedK, SchedGhost, FinePred>;

/// The constant describes these latches.
pub open spec fn k_matches(k: SchedK, cl: &CLatches) -> bool {
    &&& k.size == cl.size
    &&& k.tok_id == cl.tok_id@
    &&& k.lat_ids == cl.var_ids@
}

// ---------------------------------------------------------------------------------------------------
// The client of an acquire
// ---------------------------------------------------------------------------------------------------

/// The client of one `acquire` or `collect_pending` call for command `cid`: the thread holds `cid`'s task slot (its
/// half), and, for a wake-up, the woken token (keyed by `cid`; empty otherwise). The view's context runs ahead of
/// the exec lock within the call (one owned hash per owning step: `pos`), the two agree again when the call returns.
pub tracked struct AcqClient<'a> {
    pub inv: &'a SchedInv,
    pub slot_half: GhostVar<Map<u64, CtxView>>,
    pub wake: Map<u64, GhostIPointsTo<u64, ()>>,
    pub ghost cid: u64,
    /// The context at the call's start.
    pub ghost c_init: CtxView,
    pub ghost lock0: Lock,
    pub ghost mode_: PreKind,
    pub ghost pos_: int,
    pub ghost bound_: int,
    pub ghost steps_: Seq<SlotStep>,
}

impl<'a> AcqClient<'a> {
    pub open spec fn k(&self) -> SchedK { self.inv.constant() }

    /// The command's context as the thread holds it.
    pub open spec fn ctx(&self) -> CtxView { self.slot_half@[self.cid] }

    /// A wake-up call: the woken token is in hand.
    pub open spec fn woken(&self) -> bool { self.wake.dom().contains(self.cid) }

    /// The client's own well-formedness (`ok` less the latches).
    pub open spec fn wf(&self) -> bool {
        &&& self.k().slot_ids.len() == TASKS_SLOTS_NUM
        &&& self.slot_half.id() == self.k().slot_ids[id_index_spec(self.cid)]
        &&& self.slot_half@.contains_key(self.cid)
        &&& self.ctx().task is Some
        &&& self.lock0.wf() && self.lock0.hashes().len() <= usize::MAX
        &&& self.ctx().lock.required_hashes == self.lock0.required_hashes
        &&& self.lock0.owned_count <= self.pos_
        // the view's owned count is the position, less one after a park (the call ended)
        &&& self.ctx().lock.owned_count == (if self.ctx().parked && !self.woken() { self.pos_ - 1 } else { self.pos_ })
        &&& self.wake.dom().subset_of(set![self.cid])
        &&& (self.woken() ==> self.wake[self.cid].id() == self.k().woken_id && self.wake[self.cid]@ == (self.cid, ()) && self.ctx().parked)
        &&& (self.mode_ is Acq || self.mode_ is Collect)
        &&& (self.mode_ is Acq ==> self.bound_ == self.lock0.hashes().len())
        &&& (self.mode_ is Collect ==> self.bound_ == self.lock0.owned_count + 1)
        // the context is the initial one advanced by the steps
        &&& self.ctx() == ctx_after_steps(self.c_init, self.steps_)
    }

    /// The client of an `acquire` (`mode` `Acq`) or `collect_pending` (`mode` `Collect`) call for `cid`, from the
    /// task slot's half and, for a wake-up, the woken token.
    pub proof fn new(tracked inv: &'a SchedInv, tracked slot_half: GhostVar<Map<u64, CtxView>>, tracked wake: Map<u64, GhostIPointsTo<u64, ()>>,
        cid: u64, lock0: Lock, mode: PreKind) -> (tracked c: AcqClient<'a>)
        requires
            inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
            slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
            slot_half@.contains_key(cid), slot_half@[cid].task is Some,
            lock0.wf(), lock0.hashes().len() <= usize::MAX,
            slot_half@[cid].lock == lock0,
            wake.dom().subset_of(set![cid]),
            wake.dom().contains(cid) ==> wake[cid].id() == inv.constant().woken_id && wake[cid]@ == (cid, ()),
            slot_half@[cid].parked == wake.dom().contains(cid),
            mode is Acq || (mode is Collect && wake.dom().contains(cid) && lock0.owned_count < lock0.hashes().len()),
        ensures
            c.inv == inv, c.slot_half == slot_half, c.wake == wake, c.cid == cid, c.lock0 == lock0, c.mode_ == mode,
            c.pos_ == lock0.owned_count, c.steps_ == Seq::<SlotStep>::empty(), c.wf(), c.live(),
            c.c_init == slot_half@[cid],
            c.bound_ == (if mode is Acq { lock0.hashes().len() as int } else { lock0.owned_count + 1 }),
    {
        let tracked c = AcqClient {
            inv, slot_half, wake, cid, c_init: slot_half@[cid], lock0, mode_: mode, pos_: lock0.owned_count as int,
            bound_: if mode is Acq { lock0.hashes().len() as int } else { lock0.owned_count + 1 },
            steps_: Seq::empty(),
        };
        c
    }

    /// The call over: the task slot's half back (the context as the steps left it), and the woken tokens (none, if
    /// a step consumed the one carried).
    pub proof fn into_parts(tracked self) -> (tracked r: (GhostVar<Map<u64, CtxView>>, Map<u64, GhostIPointsTo<u64, ()>>))
        ensures r.0 == self.slot_half, r.1 == self.wake,
    {
        let tracked AcqClient { slot_half, wake, .. } = self;
        (slot_half, wake)
    }
}

impl<'a> LatchClient for AcqClient<'a> {
    type Frozen = (SchedK, u64, Lock, CtxView, PreKind, int, Map<u64, CtxView>);
    /// ... and the slot's other contexts (the half's map less this command's entry).
    open spec fn frozen(&self) -> (SchedK, u64, Lock, CtxView, PreKind, int, Map<u64, CtxView>) {
        (self.k(), self.cid, self.lock0, self.c_init, self.mode_, self.bound_, self.slot_half@.remove(self.cid))
    }
    open spec fn ok(&self, cl: &CLatches) -> bool {
        &&& k_matches(self.k(), cl)
        &&& self.wf()
    }
    open spec fn steps(&self) -> Seq<SlotStep> { self.steps_ }
    open spec fn who(&self) -> u64 { self.cid }
    open spec fn lock(&self) -> Lock { self.lock0 }
    open spec fn mode(&self) -> PreKind { self.mode_ }
    open spec fn pos(&self) -> int { self.pos_ }
    open spec fn bound(&self) -> int { self.bound_ }
    open spec fn live(&self) -> bool {
        &&& !self.ctx().parked || self.woken()
        &&& (self.mode_ is Collect ==> self.woken())
    }

    proof fn observe(tracked &self, tracked half: &GhostVar<Latch>, cl: &CLatches, p: StepPre, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let idx = id_index_spec(cid);
        lemma_slots_num();
        open_atomic_invariant_in_proof!(cred => self.inv => g => {
            let v = g.view(k);
            g.lat.tracked_borrow(p.s).agree(half);
            g.slots.tracked_borrow(idx).agree(&self.slot_half);
            assert(v.lat.slots[p.s] == half@);
            assert(v.slotted(cid) && v.ctx_of(cid) == self.ctx());
            if self.woken() {
                self.wake.tracked_borrow(cid).agree(&g.woken);
                assert(v.woken.contains(cid));
                v.lemma_ready_of_woken(cid);
            } else {
                v.lemma_ready_of_unparked(cid);
            }
            assert(self.ctx().lock.owned_count == self.pos_);
            assert(p.h == self.ctx().lock.hashes()[self.ctx().lock.owned_count as int]);
            if p.kind is Acq {
                v.lemma_acq_pre(cid, p.h);
            } else {
                v.lemma_collect_pre(cid, p.h);
            }
            assert(v.lat.slot_of(p.h) == p.s);
        });
    }

    proof fn step(tracked &mut self, tracked half: &mut GhostVar<Latch>, cl: &CLatches, st: SlotStep, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let idx = id_index_spec(cid);
        let ghost c0 = self.ctx();
        let ghost c1 = SchedView::ctx_after_acq(c0, st);
        lemma_slots_num();
        open_atomic_invariant_in_proof!(cred => self.inv => g => {
            let ghost v0 = g.view(k);
            g.lat.tracked_borrow(st.s).agree(half);
            g.slots.tracked_borrow(idx).agree(&self.slot_half);
            assert(v0.lat.slots[st.s] == st.before);
            assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
            assert(v0.lat.slot_of(st.h) == st.s);
            // ready: a fresh or continuing context is unparked; a woken one fronts its pending hash
            if self.woken() {
                self.wake.tracked_borrow(cid).agree(&g.woken);
                assert(v0.woken.contains(cid));
                v0.lemma_ready_of_woken(cid);
                // the step is the wake (the hash is fronted by `cid`: not free, not another's)
                assert(v0.lat.owner(st.h) == Some(cid));
                assert(v0.lat.queue(st.h) == st.before@);
                assert(st.kind is Wake || st.kind is Collect);
            } else {
                v0.lemma_ready_of_unparked(cid);
                // not woken (a woken command is parked)
                if v0.woken.contains(cid) {
                    v0.lemma_ready_of_woken(cid);
                    assert(false);
                }
            }
            assert(c0.lock.owned_count == self.pos_);
            // the authorities move with the halves
            g.lat.tracked_borrow_mut(st.s).update(half, st.after);
            let ghost m1 = self.slot_half@.insert(cid, c1);
            g.slots.tracked_borrow_mut(idx).update(&mut self.slot_half, m1);
            if self.woken() {
                let tracked w = self.wake.tracked_remove(cid);
                g.woken.delete_points_to(w);
            }
            let ghost v1 = g.view(k);
            assert(v1.lat.slots =~= v0.lat.slots.update(st.s, st.after));
            assert(v1.slots =~= v0.slots.update(idx, v0.slots[idx].insert(cid, c1)));
            assert(v1.woken =~= v0.woken.remove(cid));
            assert(v1.releasing =~= v0.releasing);
            SchedView::lemma_inv_acq_step(v0, v1, st);
            assert(g.wf(k));
        });
        self.pos_ = self.pos_ + 1;
        self.steps_ = self.steps_.push(st);
        assert(self.steps_.drop_last() =~= old(self).steps_);
        assert(self.slot_half@.remove(cid) =~= old(self).slot_half@.remove(cid));
    }
}

/// The context after a sequence of acquire steps (`ctx_after_acq` folded).
pub open spec fn ctx_after_steps(c0: CtxView, steps: Seq<SlotStep>) -> CtxView
    decreases steps.len(),
{
    if steps.len() == 0 { c0 } else { SchedView::ctx_after_acq(ctx_after_steps(c0, steps.drop_last()), steps.last()) }
}


// ---------------------------------------------------------------------------------------------------
// The client of a release
// ---------------------------------------------------------------------------------------------------

/// The client of one `release` call (no latch kept) for command `cid`, dequeued already: the thread holds the
/// releasing token (`cid` ↦ its lock and the index of the next hash to release); the woken tokens its steps produce
/// are collected for the wake-up loop.
pub tracked struct RelClient<'a> {
    pub inv: &'a SchedInv,
    pub rel: GhostIPointsTo<u64, (Lock, int)>,
    pub wakes: Map<u64, GhostIPointsTo<u64, ()>>,
    pub ghost cid: u64,
    pub ghost lock0: Lock,
    pub ghost steps_: Seq<SlotStep>,
}

/// The woken commands among a sequence of steps.
pub open spec fn wakes_in(steps: Seq<SlotStep>, w: u64) -> bool {
    exists|k: int| 0 <= k < steps.len() && step_wake((#[trigger] steps[k]).kind) == Some(w)
}

impl<'a> RelClient<'a> {
    pub open spec fn k(&self) -> SchedK { self.inv.constant() }

    /// The index of the next hash to release.
    pub open spec fn pos_(&self) -> int { self.rel.value().1 }

    pub open spec fn wf(&self) -> bool {
        &&& self.rel.id() == self.k().rel_id
        &&& self.rel.key() == self.cid && self.rel.value().0 == self.lock0
        &&& self.lock0.wf() && 0 <= self.pos_() <= self.lock0.owned_count
        &&& forall|w: u64| #[trigger] self.wakes.dom().contains(w) ==> self.wakes[w].id() == self.k().woken_id && self.wakes[w]@ == (w, ())
        &&& forall|w: u64| #[trigger] self.wakes.dom().contains(w) <==> wakes_in(self.steps_, w)
    }

    /// The client, from the releasing token.
    pub proof fn new(tracked inv: &'a SchedInv, tracked rel: GhostIPointsTo<u64, (Lock, int)>, cid: u64, lock0: Lock) -> (tracked c: RelClient<'a>)
        requires rel.id() == inv.constant().rel_id, rel@ == (cid, (lock0, 0int)), lock0.wf(),
        ensures
            c.inv == inv, c.rel == rel, c.cid == cid, c.lock0 == lock0, c.steps_ == Seq::<SlotStep>::empty(),
            c.wakes == Map::<u64, GhostIPointsTo<u64, ()>>::empty(), c.wf(), c.pos_() == 0,
    {
        let tracked c = RelClient { inv, rel, wakes: Map::tracked_empty(), cid, lock0, steps_: Seq::empty() };
        assert forall|w: u64| #[trigger] c.wakes.dom().contains(w) <==> wakes_in(c.steps_, w) by {
            if wakes_in(c.steps_, w) {
                let k = choose|k: int| 0 <= k < c.steps_.len() && step_wake((#[trigger] c.steps_[k]).kind) == Some(w);
            }
        }
        c
    }

    /// The release over (every owned hash released): the command leaves the releasing set; the woken tokens out.
    pub proof fn finish(tracked self, tracked cred: OpenInvariantCredit) -> (tracked wakes: Map<u64, GhostIPointsTo<u64, ()>>)
        requires self.wf(), self.pos_() == self.lock0.owned_count,
        ensures
            wakes == self.wakes,
            forall|w: u64| #[trigger] wakes.dom().contains(w) ==> wakes[w].id() == self.k().woken_id && wakes[w]@ == (w, ()),
            forall|w: u64| #[trigger] wakes.dom().contains(w) <==> wakes_in(self.steps_, w),
        opens_invariants any
    {
        let tracked RelClient { inv, rel, wakes, cid, lock0, steps_ } = self;
        let k = inv.constant();
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let ghost v0 = g.view(k);
            rel.agree(&g.releasing);
            assert(v0.releasing.dom().contains(cid) && v0.releasing[cid] == (lock0, lock0.owned_count as int));
            g.releasing.delete_points_to(rel);
            let ghost v1 = g.view(k);
            assert(v1 == (SchedView { releasing: v0.releasing.remove(cid), ..v0 }));
            SchedView::lemma_inv_rel_done(v0, v1, cid, lock0);
        });
        wakes
    }
}

impl<'a> LatchClient for RelClient<'a> {
    type Frozen = (SchedK, u64, Lock);
    open spec fn frozen(&self) -> (SchedK, u64, Lock) { (self.k(), self.cid, self.lock0) }
    open spec fn ok(&self, cl: &CLatches) -> bool {
        &&& k_matches(self.k(), cl)
        &&& self.wf()
    }
    open spec fn steps(&self) -> Seq<SlotStep> { self.steps_ }
    open spec fn who(&self) -> u64 { self.cid }
    open spec fn lock(&self) -> Lock { self.lock0 }
    open spec fn mode(&self) -> PreKind { PreKind::Rel { next: None } }
    open spec fn pos(&self) -> int { self.pos_() }
    open spec fn bound(&self) -> int { self.lock0.owned_count as int }
    open spec fn live(&self) -> bool { true }

    proof fn observe(tracked &self, tracked half: &GhostVar<Latch>, cl: &CLatches, p: StepPre, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        open_atomic_invariant_in_proof!(cred => self.inv => g => {
            let v = g.view(k);
            g.lat.tracked_borrow(p.s).agree(half);
            self.rel.agree(&g.releasing);
            assert(v.lat.slots[p.s] == half@);
            assert(v.releasing.dom().contains(cid) && v.releasing[cid] == (self.lock0, self.pos_()));
            v.lemma_rel_pre(cid, self.lock0, self.pos_());
            assert(v.lat.slot_of(p.h) == p.s);
        });
    }

    proof fn step(tracked &mut self, tracked half: &mut GhostVar<Latch>, cl: &CLatches, st: SlotStep, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let ghost j = self.pos_();
        let ghost lock0 = self.lock0;
        let ghost wake = step_wake(st.kind);
        let ghost steps0 = self.steps_;
        open_atomic_invariant_in_proof!(cred => self.inv => g => {
            let ghost v0 = g.view(k);
            g.lat.tracked_borrow(st.s).agree(half);
            self.rel.agree(&g.releasing);
            assert(v0.lat.slots[st.s] == st.before);
            assert(v0.releasing.dom().contains(cid) && v0.releasing[cid] == (lock0, j));
            assert(v0.lat.slot_of(st.h) == st.s);
            // the state after, as a value first: the step lemma says the woken command is new to the woken set
            let ghost v1 = SchedView {
                lat: LView { slots: v0.lat.slots.update(st.s, st.after), ..v0.lat },
                releasing: v0.releasing.insert(cid, (lock0, j + 1)),
                woken: if wake is Some { v0.woken.insert(wake.unwrap()) } else { v0.woken },
                ..v0
            };
            SchedView::lemma_inv_rel_step(v0, v1, st, lock0, j);
            // the authorities move
            g.lat.tracked_borrow_mut(st.s).update(half, st.after);
            self.rel.update(&mut g.releasing, (lock0, j + 1));
            if wake is Some {
                let w = wake.unwrap();
                assert(!v0.woken.contains(w));
                // not woken by an earlier step of this release: its token would say `w` is in the woken set already
                if self.wakes.dom().contains(w) {
                    self.wakes.tracked_borrow(w).agree(&g.woken);
                    assert(v0.woken.contains(w));
                    assert(false);
                }
                let tracked tok = g.woken.insert(w, ());
                self.wakes.tracked_insert(w, tok);
            }
            assert(g.view(k).lat.slots =~= v1.lat.slots);
            assert(g.view(k).releasing =~= v1.releasing);
            assert(g.view(k).woken =~= v1.woken);
            assert(g.view(k) == v1);
            assert(g.wf(k));
        });
        self.steps_ = self.steps_.push(st);
        assert forall|w: u64| #[trigger] self.wakes.dom().contains(w) <==> wakes_in(self.steps_, w) by {
            if self.wakes.dom().contains(w) {
                if wake == Some(w) { assert(step_wake(self.steps_[steps0.len() as int].kind) == Some(w)); }
                else {
                    let m = choose|m: int| 0 <= m < steps0.len() && step_wake((#[trigger] steps0[m]).kind) == Some(w);
                    assert(step_wake(self.steps_[m].kind) == Some(w));
                }
            }
            if wakes_in(self.steps_, w) {
                let m = choose|m: int| 0 <= m < self.steps_.len() && step_wake((#[trigger] self.steps_[m]).kind) == Some(w);
                if m < steps0.len() { assert(step_wake(steps0[m].kind) == Some(w)); }
            }
        }
    }
}


// ---------------------------------------------------------------------------------------------------
// The slot-level steps (the concurrent scheduler's other critical sections)
// ---------------------------------------------------------------------------------------------------

/// `gen_id`: the allocator advanced by one (the thread holds the allocator's half for the instant of the atomic);
/// the new cid's issued token out.
pub proof fn ghost_gen_id(tracked inv: &SchedInv, tracked alloc_half: &mut GhostVar<u64>, tracked cred: OpenInvariantCredit)
    -> (tracked tok: GhostIPointsTo<u64, ()>)
    requires old(alloc_half).id() == inv.constant().alloc_id, old(alloc_half)@ < u64::MAX,
    ensures
        alloc_half.id() == old(alloc_half).id(), alloc_half@ == old(alloc_half)@ + 1,
        tok.id() == inv.constant().issued_id, tok@ == (alloc_half@, ()),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let ghost cur = alloc_half@;
    let ghost new = (cur + 1) as u64;
    let tracked mut out: Map<u64, GhostIPointsTo<u64, ()>> = Map::tracked_empty();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.alloc.agree(alloc_half);
        let ghost v1 = SchedView { id_alloc: new, issued: v0.issued.insert(new), ..v0 };
        SchedView::lemma_inv_alloc(v0, v1);
        g.alloc.update(alloc_half, new);
        let tracked t = g.issued.insert(new, ());
        assert(g.view(k).issued =~= v1.issued);
        assert(g.view(k) == v1);
        out.tracked_insert(new, t);
    });
    out.tracked_remove(new)
}

/// `schedule_command`: a fresh context inserted under its task slot (the thread holds the slot: its half); the
/// issued token consumed.
pub proof fn ghost_ctx_insert(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: GhostIPointsTo<u64, ()>, cid: u64, c1: CtxView, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok.id() == inv.constant().issued_id, tok@ == (cid, ()),
        c1.lock.wf(), c1.lock.owned_count == 0, c1.toks_id == inv.constant().tok_id, c1.toks.dom() == ISet::<u64>::empty(),
        c1.task is Some, c1.task.unwrap().spec_cid() == cid, c1.task.unwrap().has_cmd(), cmd_covers(c1.task.unwrap().spec_cmd(), c1.lock),
        c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none, !c1.parked,
    ensures
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, c1),
        !old(slot_half)@.contains_key(cid),
    opens_invariants any
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.issued);
        assert(v0.issued.contains(cid));
        assert(!v0.slotted(cid));
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), issued: v0.issued.remove(cid), ..v0 };
        SchedView::lemma_inv_ctx_insert(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        g.issued.delete_points_to(tok);
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).issued =~= v1.issued);
        assert(g.view(k) == v1);
    });
}

/// A slotted context changed without touching its lock or tokens (`on_schedule`: the task taken and the context
/// owned; `try_own`; the deadline event: the callback taken): if the task is taken, its token out (keyed by the
/// cid, not pooled).
pub proof fn ghost_ctx_update(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    cid: u64, c1: CtxView, tracked cred: OpenInvariantCredit) -> (tracked taken: Map<u64, GhostIPointsTo<u64, (Task, bool)>>)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(slot_half)@.contains_key(cid),
        ({
            let c0 = old(slot_half)@[cid];
            &&& c1.lock == c0.lock && c1.toks == c0.toks && c1.toks_id == c0.toks_id && c1.parked == c0.parked
            &&& c1.woken_empty && (!c1.owned ==> c1.cb_some) && c1.pr_none
            &&& (c1.task is None ==> c1.lock.owned_count == c1.lock.hashes().len())
            &&& (c1.task is Some ==> c1.task == c0.task)
        }),
    ensures
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, c1),
        ({
            let c0 = old(slot_half)@[cid];
            let took = c1.task is None && c0.task is Some;
            &&& taken.dom() == (if took { set![cid] } else { Set::<u64>::empty() })
            &&& (took ==> taken[cid].id() == inv.constant().taken_id && taken[cid]@ == (cid, (c0.task.unwrap(), false)))
        }),
    opens_invariants any
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    let ghost c0 = slot_half@[cid];
    let ghost took = c1.task is None && c0.task is Some;
    lemma_slots_num();
    let tracked mut out: Map<u64, GhostIPointsTo<u64, (Task, bool)>> = Map::tracked_empty();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView {
            slots: v0.slots.update(idx, m1),
            taken: if took { v0.taken.insert(cid, (c0.task.unwrap(), false)) } else { v0.taken },
            ..v0
        };
        SchedView::lemma_inv_ctx_update(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        if took {
            // the task was in its context: not taken already
            if v0.taken.dom().contains(cid) { assert(v0.taken_ok(cid, v0.taken[cid].0)); assert(false); }
            let tracked t = g.taken.insert(cid, (c0.task.unwrap(), false));
            out.tracked_insert(cid, t);
        }
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).taken =~= v1.taken);
        assert(g.view(k) == v1);
    });
    assert(out.dom() =~= (if took { set![cid] } else { Set::<u64>::empty() }));
    out
}

/// A context dequeued (`dequeue_task_context`) by the thread finishing its command (it holds the slot and the task's
/// token, not pooled; the context is unparked): the context out of the slot, the releasing token in.
pub proof fn ghost_ctx_remove(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked taken_tok: GhostIPointsTo<u64, (Task, bool)>, cid: u64, tracked cred: OpenInvariantCredit)
    -> (tracked rel: GhostIPointsTo<u64, (Lock, int)>)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(slot_half)@.contains_key(cid), !old(slot_half)@[cid].parked,
        taken_tok.id() == inv.constant().taken_id, taken_tok.key() == cid, taken_tok.value().1 == false,
    ensures
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.remove(cid),
        rel.id() == inv.constant().rel_id, rel@ == (cid, (old(slot_half)@[cid].lock, 0int)),
        old(slot_half)@[cid].lock.wf(), old(slot_half)@[cid].task is None,
    opens_invariants any
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    let ghost c0 = slot_half@[cid];
    lemma_slots_num();
    let tracked mut out: Map<u64, GhostIPointsTo<u64, (Lock, int)>> = Map::tracked_empty();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        taken_tok.agree(&g.taken);
        assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
        assert(v0.taken.dom().contains(cid) && v0.taken[cid].1 == false);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.taken_ok(cid, v0.taken[cid].0));
        // unparked: not queued beyond the owned prefix (and not woken: a woken command is parked)
        assert(v0.unparked_ok(cid, c0));
        assert forall|m: int| c0.lock.owned_count <= m < c0.lock.hashes().len() implies !v0.lat.queued(#[trigger] c0.lock.hashes()[m], cid) by {}
        if v0.woken.contains(cid) { v0.lemma_ready_of_woken(cid); assert(false); }
        let ghost m1 = slot_half@.remove(cid);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), releasing: v0.releasing.insert(cid, (c0.lock, 0int)), taken: v0.taken.remove(cid), ..v0 };
        SchedView::lemma_inv_ctx_remove(v0, v1, cid);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        g.taken.delete_points_to(taken_tok);
        // not releasing already (a releasing command is not slotted)
        if v0.releasing.dom().contains(cid) { assert(v0.releasing_ok(cid, v0.releasing[cid].0, v0.releasing[cid].1)); assert(false); }
        let tracked r = g.releasing.insert(cid, (c0.lock, 0int));
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).releasing =~= v1.releasing);
        assert(g.view(k).taken =~= v1.taken);
        assert(g.view(k) == v1);
        out.tracked_insert(cid, r);
    });
    out.tracked_remove(cid)
}

/// A task pushed on the pool (`execute` → `SchedPool::enqueue`; the thread holds the pool: its half) with its token
/// (not pooled): the token goes to the pool, flagged pooled.
pub proof fn ghost_pool_push(tracked inv: &SchedInv, tracked pool_half: &mut GhostVar<Seq<Task>>,
    tracked tok: &mut GhostIPointsTo<u64, (Task, bool)>, task: Task, tracked cred: OpenInvariantCredit)
    requires
        old(pool_half).id() == inv.constant().pool_id,
        old(tok).id() == inv.constant().taken_id, old(tok)@ == (task.spec_cid(), (task, false)),
    ensures
        pool_half.id() == old(pool_half).id(), pool_half@ == old(pool_half)@.push(task),
        tok.id() == old(tok).id(), tok@ == (task.spec_cid(), (task, true)),
        forall|i: int| 0 <= i < old(pool_half)@.len() ==> (#[trigger] old(pool_half)@[i]).spec_cid() != task.spec_cid(),
    opens_invariants any
{
    let k = inv.constant();
    let ghost tc = task.spec_cid();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.pool.agree(pool_half);
        tok.agree(&g.taken);
        // not in the pool: a pooled task is flagged so
        assert forall|i: int| 0 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != tc by {
            assert(v0.taken[v0.pool[i].spec_cid()] == (v0.pool[i], true));
        }
        let ghost v1 = SchedView { pool: v0.pool.push(task), taken: v0.taken.insert(tc, (task, true)), ..v0 };
        SchedView::lemma_inv_pool_push(v0, v1, task);
        g.pool.update(pool_half, v0.pool.push(task));
        tok.update(&mut g.taken, (task, true));
        assert(g.view(k).taken =~= v1.taken);
        assert(g.view(k) == v1);
    });
}

/// The pool's first task taken by the executing thread (`next_ready`): its token out of the pool, flagged not pooled.
pub proof fn ghost_pool_pop(tracked inv: &SchedInv, tracked pool_half: &mut GhostVar<Seq<Task>>,
    tracked tok: &mut GhostIPointsTo<u64, (Task, bool)>, tracked cred: OpenInvariantCredit)
    requires
        old(pool_half).id() == inv.constant().pool_id, old(pool_half)@.len() > 0,
        old(tok).id() == inv.constant().taken_id, old(tok).key() == old(pool_half)@[0].spec_cid(),
    ensures
        pool_half.id() == old(pool_half).id(), pool_half@ == old(pool_half)@.drop_first(),
        tok.id() == old(tok).id(), tok@ == (old(pool_half)@[0].spec_cid(), (old(pool_half)@[0], false)),
    opens_invariants any
{
    let k = inv.constant();
    let ghost t0 = pool_half@[0];
    let ghost tc = t0.spec_cid();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.pool.agree(pool_half);
        tok.agree(&g.taken);
        let ghost v1 = SchedView { pool: v0.pool.drop_first(), taken: v0.taken.insert(tc, (t0, false)), ..v0 };
        SchedView::lemma_inv_pool_pop(v0, v1);
        g.pool.update(pool_half, v0.pool.drop_first());
        tok.update(&mut g.taken, (t0, false));
        assert(g.view(k).taken =~= v1.taken);
        assert(g.view(k) == v1);
    });
}


/// An issued cid is unslotted: the thread holding its task slot's half (and the token) reads the slot without it.
pub proof fn ghost_issued_unslotted(tracked inv: &SchedInv, tracked slot_half: &GhostVar<Map<u64, CtxView>>,
    tracked tok: &GhostIPointsTo<u64, ()>, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok.id() == inv.constant().issued_id, tok@ == (cid, ()),
    ensures !slot_half@.contains_key(cid),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.issued);
        assert(v0.issued.contains(cid));
        assert(!v0.slotted(cid));
    });
}

/// The context of a command as the exec `acquire` leaves it equals the view's (the initial context advanced by the
/// call's steps): the lock's owned count, the tokens (the old ones kept, the collected ones reading the slots'), the
/// parked flag.
pub proof fn lemma_acq_ctx_exec(c0: CtxView, steps: Seq<SlotStep>, l0: Lock, lock1: Lock, mine1: IMap<u64, HashSlice>, who: u64, r: bool)
    requires
        c0.lock == l0, l0.wf(), c0.toks.dom() == hash_set(l0.owned()),
        acq_steps(Seq::<SlotStep>::empty(), steps, l0, lock1.owned_count as int, who, r),
        lock1.required_hashes == l0.required_hashes, l0.owned_count <= lock1.owned_count, lock1.owned_count <= lock1.hashes().len(),
        lock1.hashes().len() <= usize::MAX,
        mine1.dom() == hash_set(lock1.owned()),
        forall|h: u64| c0.toks.dom().contains(h) ==> #[trigger] mine1[h] == c0.toks[h],
        toks_of_steps(steps, 0, mine1),
        steps.len() > 0 || !c0.parked,
    ensures ctx_after_steps(c0, steps) == (CtxView { lock: lock1, toks: mine1, parked: !r, ..c0 }),
{
    lemma_acq_ctx_exec_upto(c0, steps, l0, lock1, mine1, who, r, steps.len() as int);
    let n = steps.len() as int;
    let c = ctx_after_steps(c0, steps);
    assert(steps.take(n) =~= steps);
    // the final step count: all owning (if `r`) or all but the last
    let owning = if r { n } else { n - 1 };
    assert(c.lock.owned_count == l0.owned_count + owning);
    assert(c.lock.owned_count == lock1.owned_count);
    assert(c.toks.dom() =~= mine1.dom()) by {
        assert(hash_set(l0.hashes().take(lock1.owned_count as int)) =~= hash_set(lock1.owned()));
    }
    assert(c.toks =~= mine1);
    if n == 0 { assert(r); } else { assert(c.parked == (steps[n - 1].kind is Park)); }
}

/// The view's context after the first `k` steps: the lock's owned count advanced by the owning steps among them,
/// the tokens the initial ones plus the owning steps' hashes (reading the slots'), parked iff the `k`th step parks.
pub proof fn lemma_acq_ctx_exec_upto(c0: CtxView, steps: Seq<SlotStep>, l0: Lock, lock1: Lock, mine1: IMap<u64, HashSlice>, who: u64, r: bool, k: int)
    requires
        c0.lock == l0, l0.wf(), c0.toks.dom() == hash_set(l0.owned()),
        acq_steps(Seq::<SlotStep>::empty(), steps, l0, lock1.owned_count as int, who, r),
        lock1.required_hashes == l0.required_hashes, l0.owned_count <= lock1.owned_count, lock1.owned_count <= lock1.hashes().len(),
        lock1.hashes().len() <= usize::MAX,
        mine1.dom() == hash_set(lock1.owned()),
        forall|h: u64| c0.toks.dom().contains(h) ==> #[trigger] mine1[h] == c0.toks[h],
        toks_of_steps(steps, 0, mine1),
        0 <= k <= steps.len(),
    ensures
        ({
            let c = ctx_after_steps(c0, steps.take(k));
            let owning = if k == steps.len() && !r { k - 1 } else { k };
            &&& c.lock.required_hashes == l0.required_hashes
            &&& c.lock.owned_count == l0.owned_count + owning
            &&& c.toks.dom() == hash_set(l0.hashes().take(l0.owned_count + owning))
            &&& forall|h: u64| #[trigger] c.toks.dom().contains(h) ==> mine1.dom().contains(h) && c.toks[h] == mine1[h]
            &&& c.parked == (if k > 0 { steps[k - 1].kind is Park } else { c0.parked })
            &&& c.task == c0.task && c.owned == c0.owned && c.cb_some == c0.cb_some && c.pr_none == c0.pr_none
            &&& c.woken_empty == c0.woken_empty && c.toks_id == c0.toks_id
        }),
    decreases k,
{
    let owned0 = l0.owned_count as int;
    let owned1 = lock1.owned_count as int;
    if k == 0 {
        assert(steps.take(0) =~= Seq::<SlotStep>::empty());
        assert(l0.hashes().take(owned0) == l0.owned());
    } else {
        lemma_acq_ctx_exec_upto(c0, steps, l0, lock1, mine1, who, r, k - 1);
        let pre = steps.take(k - 1);
        let cur = steps.take(k);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == steps[k - 1]);
        let st = steps[k - 1];
        let cp = ctx_after_steps(c0, pre);
        let c = ctx_after_steps(c0, cur);
        assert(c == SchedView::ctx_after_acq(cp, st));
        // the step's facts
        assert(acq_step_ok(st, l0, k - 1, who));
        let owning_prev = if k - 1 == steps.len() && !r { k - 2 } else { k - 1 };
        assert(owning_prev == k - 1);
        assert(st.h == l0.hashes()[owned0 + (k - 1)]);
        let owns = st.kind is Own || st.kind is Wake || st.kind is Collect;
        if k < steps.len() || r {
            // an owning step (the last one parks only if the call failed)
            assert(st.kind is Own || st.kind is Wake);
            assert(c.lock.owned_count == owned0 + k);
            assert forall|h: u64| #[trigger] c.toks.dom().contains(h) == hash_set(l0.hashes().take(owned0 + k)).contains(h) by {
                LView::lemma_take_push_contains(l0.hashes(), owned0 + (k - 1), h);
                if h == st.h {
                    assert(l0.hashes().take(owned0 + k)[owned0 + (k - 1)] == st.h);
                } else {
                    assert(c.toks.dom().contains(h) == cp.toks.dom().contains(h));
                }
            }
            assert(c.toks.dom() =~= hash_set(l0.hashes().take(owned0 + k)));
            assert forall|h: u64| #[trigger] c.toks.dom().contains(h) implies mine1.dom().contains(h) && c.toks[h] == mine1[h] by {
                if h == st.h {
                    assert(mine1[st.h] == st.before.toks@@[st.h]);
                    assert(c.toks[h] == st.before.toks@@[st.h]);
                } else {
                    assert(c.toks[h] == cp.toks[h]);
                }
            }
        } else {
            assert(st.kind is Park);
            assert(c.lock.owned_count == owned0 + (k - 1));
            assert(c.toks == cp.toks);
        }
    }
}
} // verus!
