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
use super::clatch::{CLatches, LatchClient, SlotStep, StepKind, StepPre, PreKind, valid_step, pre_facts, kind_in_mode};
use super::sched_view::{CtxView, SchedView};
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num};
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
}

/// The authorities: the invariant's content.
pub tracked struct SchedGhost {
    pub lat: Map<int, GhostVarAuth<Latch>>,
    pub slots: Map<int, GhostVarAuth<Map<u64, CtxView>>>,
    pub alloc: GhostVarAuth<u64>,
    pub pool: GhostVarAuth<Seq<Task>>,
    pub releasing: GhostIMapAuth<u64, (Lock, int)>,
    pub woken: GhostIMapAuth<u64, ()>,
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
    pub ghost lock0: Lock,
    pub ghost mode_: PreKind,
    pub ghost pos_: int,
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
    }
}

impl<'a> LatchClient for AcqClient<'a> {
    open spec fn ok(&self, cl: &CLatches) -> bool {
        &&& k_matches(self.k(), cl)
        &&& self.wf()
    }
    open spec fn steps(&self) -> Seq<SlotStep> { self.steps_ }
    open spec fn who(&self) -> u64 { self.cid }
    open spec fn lock(&self) -> Lock { self.lock0 }
    open spec fn mode(&self) -> PreKind { self.mode_ }
    open spec fn pos(&self) -> int { self.pos_ }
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
    }
}

} // verus!
