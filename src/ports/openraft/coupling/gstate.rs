//! [O4] The ghost state of the openraft port and the ghost operations on it (coupling.md §1).
//!
//! The ghost state lives on `RaftState`, not on the Engine: since TO3 the handlers are associated
//! functions that receive the Engine's fields one by one (`config`, `state`, `output`, `leader`, ...),
//! and every handler that changes protocol state receives `state`. It is one field, `ghost`, so that
//! `RaftState`'s derived `Debug`/`PartialEq` (which `Ghost` does not implement) still apply: the
//! wrapper's are written by hand, outside `verus!` (ghost state is invisible to the code).
//!
//! The ghost operations are raft-rs A3's (`src/ports/raftrs/coupling.rs` `open_recv` .. `close_seg`),
//! stated over the log alone: `log_ok` (every closed segment refines, the log is well formed and
//! routed) is what they keep; the coupling with the code (`view.rs`) is the caller's.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, replay, apply_set, log_inv, wf as log_wf, fully_closed,
    seg_state, seg_sends, seg_trigger, last_boundary, action_holds, label_compatible, routed, seg_dsts_ok,
    lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_routed_push_non_close,
    lemma_routed_push_close, lemma_fully_closed_props,
};
use crate::ports::openraft::raft_state::RaftState;
use crate::protocol::RaftOR::ghost_log::RaftOrP;
use crate::ports::openraft::coupling::tickets::{TLog, Open, empty_tlog, view, cert, raw_state, raw_recorded, open_at, tl_ok, lemma_tl_empty, lemma_view_ok,
    tl_group_open, tl_close_upto, tl_extend, layer_disc, io_le, dep_le, releasable};
use crate::ports::openraft::coupling::segment::{segment_ok, apply_sets, send_msgs};
use crate::ports::openraft::raft_state::IOId;
use crate::protocol::RaftOR::raft::{LFlush, LTimeout};
use crate::protocol::RaftOR::membership::timeout_ok;
use crate::protocol::RaftOR::ghost_log::{lemma_no_send_entries};

use crate::ports::openraft::coupling::tlh::TlHandle; // [A21]

verus! {

broadcast use {crate::ports::openraft::coupling::tlh::TlHandle::lemma_spec_of, crate::ports::openraft::coupling::tlh::TlHandle::lemma_of_view}; // [A21] a handle is its value


/// The ghost fields (coupling.md §1).
pub struct GhostState {
    /// [O10-13] the ghost log: a history with open tickets (`tickets.rs`)
    pub tl: Tracked<TlHandle>, // [A21] changed only by an allowed change, a rollback or a restart
    /// the spec constants: `my_id = rank(id)`, the servers and the initial voters as ranks
    pub c: Ghost<LConstants>,
    /// the static node set (K1); `rank` over it is the index space
    pub universe: Ghost<Set<u64>>,
    /// the shadow log: the spec entries of indices 1.. that the node holds (§2.1)
    pub log_g: Ghost<Seq<LLogEntry>>,
    /// the spec's grant record: whether a vote was granted (or cast for itself) at the current term,
    /// and to whom (§2.3; the spec keeps `voted_for` when `has_voted` drops, so both are ghost)
    pub voted_g: Ghost<bool>,
    pub voted_for_g: Ghost<int>,
    /// the spec's per-role records, kept across role changes as the spec keeps them
    pub votes_g: Ghost<Set<int>>,
    pub match_g: Ghost<Map<u64, u64>>,
    pub next_g: Ghost<Map<u64, u64>>,
    /// S8's durable prefix and the sent prefix under the current leader id (ghost: a non-leader's log change is
    /// durable with its step in the spec, while the code flushes later; the certificates of O4-6 tie them)
    pub durable_g: Ghost<int>,
    pub sent_g: Ghost<int>,
    /// S6's accepted prefix (tied to the code's accepted log IO on the follower path, O4-4)
    pub accepted_g: Ghost<int>,
    /// S7's read queue and retired contexts
    pub reads_g: Ghost<Seq<LReadReq>>,
    pub served_g: Ghost<Set<int>>,
    /// [O4-7] the next fresh read context (S7's contexts are the counter's values)
    pub next_ctx_g: Ghost<int>,
    /// [O4-7] each read context's key: the instant its read was queued at (`min_quorum_acked_at`)
    pub rkeys_g: Ghost<Map<int, crate::ports::openraft::type_config::alias::InstantOf>>,
}

impl GhostState {
    /// A fresh node's ghost state: the empty log; the constants are set by `Engine::ghost_init`.
    pub fn new() -> (r: Self)
        ensures r.fresh(),
    {
        let tracked tl0;
        proof { lemma_tl_empty(arbitrary()); assert(tl_ok(empty_tlog(), arbitrary())); assert(crate::ports::openraft::coupling::tlh::tl_rule_ok(empty_tlog())); tl0 = TlHandle::new(empty_tlog()); } // [A21]
        GhostState {
            tl: Tracked(tl0),
            c: Ghost(arbitrary()),
            universe: Ghost(arbitrary()),
            log_g: Ghost(Seq::empty()),
            voted_g: Ghost(false),
            voted_for_g: Ghost(0),
            votes_g: Ghost(Set::empty()),
            match_g: Ghost(Map::empty()),
            next_g: Ghost(Map::empty()),
            durable_g: Ghost(0),
            sent_g: Ghost(0),
            accepted_g: Ghost(0),
            reads_g: Ghost(Seq::empty()),
            served_g: Ghost(Set::empty()),
            next_ctx_g: Ghost(1),
            rkeys_g: Ghost(Map::empty()),
        }
    }

    pub open spec fn fresh(&self) -> bool {
        &&& self.tl@@ == empty_tlog()
        &&& self.log_g@ == Seq::<LLogEntry>::empty()
        &&& self.voted_g@ == false
        &&& self.voted_for_g@ == 0
        &&& self.votes_g@ == Set::<int>::empty()
        &&& self.match_g@ == Map::<u64, u64>::empty()
        &&& self.next_g@ == Map::<u64, u64>::empty()
        &&& self.durable_g@ == 0
        &&& self.sent_g@ == 0
        &&& self.accepted_g@ == 0
        &&& self.reads_g@ == Seq::<LReadReq>::empty()
        &&& self.served_g@ == Set::<int>::empty()
        &&& self.next_ctx_g@ >= 1   // [O4-7]
    }
}


impl RaftState {
    /// [O10-13] The sequential view of the ghost log: the certified log, then every open ticket's group
    /// as if closed at once (`tickets.rs`). It replays to the raw state; the step lemmas compute it.
    pub open spec fn glog(&self) -> Seq<Entry> { view(self.gs.tl@@) }

    /// [StateMatch 1a] The spec state the coupling's predicates read (`theory/contract-framework.md` §8.4, rule 5):
    /// the eleven mirrored fields from the mirrors, the rest (which those predicates do not read) from the replay.
    /// Phase 1b takes the eleven from the replay too, a field at a time; then this is `replay(self.glog())`.
    pub open spec fn gview(&self) -> LState {
        LState {
            has_voted: self.gs.voted_g@, voted_for: self.gs.voted_for_g@, log: self.gs.log_g@,
            votes_granted: self.gs.votes_g@, match_index: self.gs.match_g@, next_index: self.gs.next_g@,
            pending_reads: self.gs.reads_g@, served_ctxs: self.gs.served_g@,
            accepted: self.gs.accepted_g@, durable_len: self.gs.durable_g@, sent_len: self.gs.sent_g@,
            ..replay(self.glog())
        }
    }

    /// [O10-13] The certified log: what the refinement, the composition and a restart read.
    pub open spec fn gcert(&self) -> Seq<Entry> { cert(self.gs.tl@@) }

    pub open spec fn gc(&self) -> LConstants { self.gs.c@ }

    /// The log layer's invariant: [O10-13] the ticket history refines and its ledger is well formed
    /// (`tl_ok`), and the sequential view is a closed, refining, well-formed, routed log (what the step
    /// lemmas read; a consequence of `tl_ok`, carried so that they need no lemma call).
    pub open spec fn log_ok(&self) -> bool {
        &&& tl_ok(self.gs.tl@@, self.gc())
        &&& crate::ports::openraft::coupling::ahead::ahead_ok(self.gs.tl@@, self.gc())   // [O12] every send is certified or a recorded send of an open ticket; an early one's action holds from the certified state
        &&& crate::ports::openraft::coupling::keep::keep_ok(self.gs.tl@@)   // [O12-3] what a restart may keep: a leader's tickets sit behind a claiming ticket whose sends are out
        &&& crate::ports::openraft::coupling::cover::cover_ok(self.gs.tl@@, self.vote.data, self.io_state.log_progress.accepted)   // [O12-2] coverage: the open dependencies are bounded by the vote, so a vote refusal is always marked early
        &&& log_inv(self.glog(), self.gc())
        &&& log_wf(self.glog())
        &&& routed(self.glog())
        &&& fully_closed(self.glog())
        &&& crate::protocol::ghost_log_tickets_bridge::seq_disc::<RaftOrP>(self.glog())
        &&& crate::protocol::ghost_log_tickets_bridge::canonical::<RaftOrP>(self.glog())
    }

    /// Only the ghost log changed.
    pub open spec fn log_frame(&self, pre: &RaftState) -> bool {
        *self == (RaftState { gs: GhostState { tl: self.gs.tl, ..pre.gs }, ..*pre })
    }

    // -----------------------------------------------------------
    // [O10-13] The ticket operations: a step opens a ticket (`record_segment_if`, `ghost_extend`,
    // `segment.rs`) and settles; the flush report settles (`ghost_settle`). A settle first records the
    // sends of every open ticket the flushed io releases (`rel`: the host's condition on the reply), then
    // closes the leading tickets whose io it covers (`dep`: monotone in opening order, so the leading
    // closable prefix is every closable ticket).
    // -----------------------------------------------------------

    /// The io the Engine has accepted by the step.
    pub open spec fn dep_now(&self) -> Option<IOId> { self.io_state.log_progress.accepted }

    /// [O12-2] What a recording owes the coverage invariant (`cover.rs`): a label the specification lets
    /// raise the term keeps it here, or the accepted io is the vote's and every open dependency is below
    /// it (`lemma_cover_raise`, right after the vote grew); a refusal writes nothing and is held on the
    /// vote's io. Trivial for every other label.
    pub open spec fn rec_ok(&self, sets: Seq<(LogField, LogValue)>, label: ActionLabel, hold: Option<IOId>) -> bool {
        &&& (!crate::ports::openraft::coupling::ahead::may_raise_term(label)
            || apply_sets(replay(self.glog()), sets).current_term == replay(self.glog()).current_term
            || self.raised())
        &&& (label is RejectVote ==> sets.len() == 0 && hold == Some(IOId::of_vote_spec(self.vote.data)))
    }

    /// [O12-3] What a recording owes `keep_ok` (`keep.rs`): a claiming ticket held on an io leaves the node a
    /// follower; a plain ticket is recorded by a node that is not a follower. Trivial for a ticket that is
    /// neither (no sends, or a label of the vote's or the follower's with `hold` none).
    pub open spec fn rec_keep(&self, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel, hold: Option<IOId>) -> bool {
        crate::ports::openraft::coupling::keep::rec_keep_pre(replay(self.glog()), hold, sets, sends, label)
    }

    /// [O12-2] The state right after the vote grew strictly: the accepted io is the new vote's, and every
    /// open ticket's dependency is below it. What a term-changing recording asks (`lemma_vote_raised`).
    pub open spec fn raised(&self) -> bool {
        &&& self.dep_now() == Some(IOId::of_vote_spec(self.vote.data))
        &&& crate::ports::openraft::coupling::cover::all_below(self.gs.tl@@, self.vote.data)
    }

    /// [O12-2] The accepted io is bounded by the vote: `wf`'s clause, in the coverage invariant's words.
    pub proof fn lemma_wf_dvl(&self)
        requires self.wf(),
        ensures crate::ports::openraft::coupling::cover::dvl(self.io_state.log_progress.accepted, self.vote.data),
    {
        reveal(RaftState::wf);
    }

    /// [O12-2] The vote grew strictly over a state with the log invariant, the ghost state as it was: the
    /// log invariant holds at the new vote and accepted io, and every open dependency is below the new
    /// vote's io.
    pub proof fn lemma_vote_raised(pre: RaftState, post: RaftState)
        requires
            pre.log_ok(), post.gs == pre.gs,
            crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(post.vote.data.leader_id, post.vote.data.committed, pre.vote.data.leader_id, pre.vote.data.committed) == Some(core::cmp::Ordering::Greater),
            crate::ports::openraft::coupling::cover::dvl(post.io_state.log_progress.accepted, post.vote.data), post.io_state.log_progress.accepted is Some,
            dep_le(pre.io_state.log_progress.accepted, post.io_state.log_progress.accepted),   // [O12-3, S1] the accepted io only grows
        ensures
            post.log_ok(),
            crate::ports::openraft::coupling::cover::all_below(post.gs.tl@@, post.vote.data),
    {
        crate::ports::openraft::coupling::cover::lemma_cover_raise(pre.gs.tl@@, pre.vote.data, pre.io_state.log_progress.accepted, post.vote.data, post.io_state.log_progress.accepted);
    }

    /// [O12-2] `update_vote`'s outcome over a state with the log invariant, the ghost state as it was: the
    /// vote is the same with the same accepted io, or it is at least the old one and the accepted io is
    /// the new vote's when it is strictly greater (else the old one). The log invariant holds after, and a
    /// strictly greater vote leaves the state `raised`.
    pub proof fn lemma_vote_moved(pre: RaftState, post: RaftState)
        requires
            pre.log_ok(), post.gs == pre.gs,
            (post.vote.data == pre.vote.data && post.io_state.log_progress.accepted == pre.io_state.log_progress.accepted) || ({
                let o = crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(post.vote.data.leader_id, post.vote.data.committed, pre.vote.data.leader_id, pre.vote.data.committed);
                &&& crate::ports::openraft::shims::verus_glue::is_ge(o)
                &&& post.io_state.log_progress.accepted == (if o == Some(core::cmp::Ordering::Greater) { Some(IOId::of_vote_spec(post.vote.data)) } else { pre.io_state.log_progress.accepted })
            }),
        ensures
            post.log_ok(),
            crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(post.vote.data.leader_id, post.vote.data.committed, pre.vote.data.leader_id, pre.vote.data.committed) == Some(core::cmp::Ordering::Greater)
                && post.vote.data != pre.vote.data ==> post.raised(),
    {
        let o = crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(post.vote.data.leader_id, post.vote.data.committed, pre.vote.data.leader_id, pre.vote.data.committed);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(post.vote.data.leader_id, post.vote.data.committed, pre.vote.data.leader_id, pre.vote.data.committed);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(pre.vote.data.leader_id, pre.vote.data.committed);
        if post.vote.data == pre.vote.data || o != Some(core::cmp::Ordering::Greater) {
            assert(post.vote.data == pre.vote.data);
            assert(post.io_state.log_progress.accepted == pre.io_state.log_progress.accepted);
            assert(post.log_ok());
        } else {
            crate::ports::openraft::coupling::cover::lemma_dvl_vote(post.vote.data);
            crate::ports::openraft::coupling::cover::lemma_cover_parts(pre.gs.tl@@, pre.vote.data, pre.io_state.log_progress.accepted);
            crate::ports::openraft::coupling::cover::lemma_dvl_raise(pre.io_state.log_progress.accepted, pre.vote.data, post.vote.data);   // [O12-3, S1] the old accepted io is below the new vote's
            Self::lemma_vote_raised(pre, post);
        }
    }

    /// [O12-2] The accepted io moved under the same vote, the ghost state as it was.
    pub proof fn lemma_acc_moved(pre: RaftState, post: RaftState)
        requires
            pre.log_ok(), post.gs == pre.gs, post.vote.data == pre.vote.data,
            crate::ports::openraft::coupling::cover::dvl(post.io_state.log_progress.accepted, post.vote.data),
            dep_le(pre.io_state.log_progress.accepted, post.io_state.log_progress.accepted),   // [O12-3, S1] the accepted io only grows
        ensures post.log_ok(),
    {
        crate::ports::openraft::coupling::cover::lemma_cover_acc(pre.gs.tl@@, pre.vote.data, pre.io_state.log_progress.accepted, post.io_state.log_progress.accepted);
    }

    /// [O12-2] The same from well-formedness: the state moved under the same vote, the ghost state as it was.
    pub proof fn lemma_log_ok_wf(pre: RaftState, post: RaftState)
        requires
            pre.log_ok(), post.gs == pre.gs, post.vote.data == pre.vote.data, post.wf(),
            dep_le(pre.io_state.log_progress.accepted, post.io_state.log_progress.accepted),   // [O12-3, S1]
        ensures post.log_ok(),
    {
        post.lemma_wf_dvl();
        Self::lemma_acc_moved(pre, post);
    }

    /// [O12-2] Nothing accepted yet (a fresh store): the log invariant holds at any vote.
    pub proof fn lemma_log_ok_revote(pre: RaftState, post: RaftState)
        requires
            pre.log_ok(), post.gs == pre.gs,
            pre.io_state.log_progress.accepted is None, post.io_state.log_progress.accepted is None,
        ensures post.log_ok(),
    {
        crate::ports::openraft::coupling::cover::lemma_cover_revote(pre.gs.tl@@, pre.vote.data, post.vote.data);
    }

    /// [O12-2] The same for a multi-segment step: it leaves the term where it was.
    pub open spec fn ext_ok(&self, l2: Seq<Entry>, hold: Option<IOId>) -> bool {
        &&& replay(l2).current_term == replay(self.glog()).current_term
        // [O12-3] sent at the step by a node that is not a follower, or held by one the step leaves a follower
        &&& (hold is None ==> !(replay(self.glog()).role is Follower))
        &&& (hold is Some ==> replay(l2).role is Follower)
    }

    /// The io the host has reported flushed.
    pub open spec fn flushed_now(&self) -> Option<IOId> { self.io_state.log_progress.flushed }

    /// Every message raw-recorded before is raw-recorded after.
    pub open spec fn raw_grows(pre: &RaftState, post: &RaftState) -> bool {
        &&& forall|m: LRaftMessage| raw_recorded(pre.gs.tl@@, m) ==> raw_recorded(post.gs.tl@@, m)
        &&& crate::ports::openraft::coupling::kept::outs_stay(pre.gs.tl@@, post.gs.tl@@)   // [O13-6] by position: an out position stays out
    }

    /// [O11] `H ⪯ H'` of the step contract (`theory/contract-framework.md` §8.2): the certified log only grows (the
    /// log the refinement, the composition and a restart read) and every send stays recorded in the raw history.
    pub open spec fn log_grows(pre: &RaftState, post: &RaftState) -> bool {
        &&& pre.gcert().is_prefix_of(post.gcert())
        &&& Self::raw_grows(pre, post)
        &&& pre.glog().is_prefix_of(post.glog())   // [A20-7] the sequential view grows too: the log a run without a crash reads
        &&& crate::ports::openraft::coupling::segment::recvs_in(post.glog(), pre.glog().len() as int, Set::empty())   // [A20-7] and records no receipt: the step was handed nothing
        &&& post.gs.universe == pre.gs.universe && post.gs.c == pre.gs.c   // [A20-7] the index space and the constants stay
    }

    /// [A20-7] The growth of a step that was handed messages: as `log_grows`, but the view may record receipts, of
    /// `allowed` only (the readings of what the step was handed, each with its sender). IOMatch's receive half.
    pub open spec fn log_grows_in(pre: &RaftState, post: &RaftState, allowed: Set<(int, LRaftMessage)>) -> bool {
        &&& pre.gcert().is_prefix_of(post.gcert())
        &&& Self::raw_grows(pre, post)
        &&& pre.glog().is_prefix_of(post.glog())
        &&& crate::ports::openraft::coupling::segment::recvs_in(post.glog(), pre.glog().len() as int, allowed)
        &&& post.gs.universe == pre.gs.universe && post.gs.c == pre.gs.c
    }

    /// The message is owed by an open ticket whose sends the io `rel` releases.
    pub open spec fn owed_by(&self, rel: Option<IOId>, m: LRaftMessage) -> bool { tl_owed_by(self.gs.tl@@, rel, m) }

    /// [O10-13] A ticket operation keeps every bound: what was owed on `rel` is raw-recorded or still owed on `rel`.
    pub open spec fn bounds_kept(pre: &RaftState, post: &RaftState) -> bool { tl_bounds_kept(pre.gs.tl@@, post.gs.tl@@) }

    /// [O10-13] IOMatch for a reply the host sends once io `rel` has flushed: it is in the raw history (the
    /// io had flushed by the step) or owed by a ticket on `rel` (recorded at the flush report that covers it).
    pub open spec fn reply_bound(&self, rel: Option<IOId>, m: LRaftMessage) -> bool {
        raw_recorded(self.gs.tl@@, m) || self.owed_by(rel, m)
    }

    /// [O10-13] What a settle released: the sends of every ticket whose release io the flushed io covers are
    /// in the raw history.
    pub open spec fn released(pre: &RaftState, post: &RaftState) -> bool {
        forall|i: int, k: int| #![trigger open_at(pre.gs.tl@@, i).sends[k]]
            0 <= i < pre.gs.tl@@.opens.len() && releasable(open_at(pre.gs.tl@@, i).rel, post.flushed_now()) && 0 <= k < open_at(pre.gs.tl@@, i).sends.len()
            ==> raw_recorded(post.gs.tl@@, open_at(pre.gs.tl@@, i).sends[k].1)
    }

    /// [O10-13] Nothing closable is open: every open ticket's io is beyond the flushed io.
    pub open spec fn settled(&self) -> bool {
        forall|i: int| 0 <= i < self.gs.tl@@.opens.len() ==> !releasable((#[trigger] open_at(self.gs.tl@@, i)).dep, self.flushed_now())
    }

    /// [O10-13] Quiet: what a settle leaves and every ticket operation re-establishes -- nothing closable is open,
    /// and every ticket whose release io has flushed has its sends recorded. The flushed cursor moves only at
    /// `handle_local_io`, which settles, and the ghost log only through the operations, so it holds at every
    /// step's end; it is carried by the operations' postconditions (`tick_post`), not yet by `inv`.
    pub open spec fn quiet(&self) -> bool {
        &&& crate::ports::openraft::coupling::tickets::settled_now(self.gs.tl@@, self.flushed_now())
        &&& crate::ports::openraft::coupling::tickets::released_now(self.gs.tl@@, self.flushed_now())
    }

    /// [O10-13] What a segment's recording says of its sends (opaque: a caller that needs it reveals it, the others
    /// carry one atom): recorded now if the host sends them at the step (`hold` none), else recorded already or
    /// owed by a ticket on the host's io.
    #[verifier::opaque]
    pub open spec fn sends_bound(pre: RaftState, post: RaftState, cond: bool, hold: Option<IOId>, sends: Seq<(int, LRaftMessage)>) -> bool {
        &&& cond && hold is None ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(post.gs.tl@@, sends[k].1)
        &&& cond ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(post.gs.tl@@, sends[k].1) || post.owed_by(hold, sends[k].1)
    }

    /// [O10-13] What every ticket operation says beyond the view (opaque: one atom in a caller's context; a caller
    /// that needs a part reveals it): the raw history grows, the bounds are kept, the certified log grows, nothing
    /// closable stays open.
    #[verifier::opaque]
    pub open spec fn tick_post(pre: RaftState, post: RaftState) -> bool {
        &&& Self::raw_grows(&pre, &post)
        &&& Self::bounds_kept(&pre, &post)
        &&& pre.gcert().is_prefix_of(post.gcert())
        &&& post.quiet()
    }

    /// [O10-13] A recorded segment's send is bound (raw-recorded, or owed on the host's io): `sends_bound`, opened.
    pub proof fn lemma_bound_of_segment(pre: RaftState, post: RaftState, cond: bool, hold: Option<IOId>, sends: Seq<(int, LRaftMessage)>, k: int)
        requires Self::sends_bound(pre, post, cond, hold, sends), cond, 0 <= k < sends.len(),
        ensures post.reply_bound(hold, sends[k].1),
    {
        reveal(RaftState::sends_bound);
    }

    /// [O10-13] At a step boundary, a reply bound on an io the host has flushed is in the raw history: what the
    /// host's "send once `IOFlushed`" rule needs of the ghost (`log_ok`'s `released_now`).
    pub proof fn lemma_bound_released(st: RaftState, rel: Option<IOId>, m: LRaftMessage)
        requires st.quiet(), st.reply_bound(rel, m), releasable(rel, st.flushed_now()),
        ensures raw_recorded(st.gs.tl@@, m),
    {
        if !raw_recorded(st.gs.tl@@, m) {
            let i = choose|i: int| 0 <= i < st.gs.tl@@.opens.len() && (#[trigger] open_at(st.gs.tl@@, i)).rel == rel && open_at(st.gs.tl@@, i).sent is None
                && send_msgs(open_at(st.gs.tl@@, i).sends).contains(m);
            assert(open_at(st.gs.tl@@, i).sent is Some);
        }
    }

    /// [O10-13] A bound survives a ticket operation: `tick_post`, opened.
    pub proof fn lemma_bound_kept(pre: RaftState, post: RaftState, rel: Option<IOId>, m: LRaftMessage)
        requires pre.reply_bound(rel, m), Self::tick_post(pre, post),
        ensures post.reply_bound(rel, m),
    {
        reveal(RaftState::tick_post);
    }

    /// [O10-13] A ticket operation's raw growth and kept bounds, opened from the bundle (what the reply binding's
    /// transport needs; a caller keeps `tick_post` as one atom).
    pub proof fn lemma_tick_grows(pre: RaftState, post: RaftState)
        requires Self::tick_post(pre, post),
        ensures Self::raw_grows(&pre, &post), Self::bounds_kept(&pre, &post), pre.gcert().is_prefix_of(post.gcert()),
    {
        reveal(RaftState::tick_post);
    }

    /// [O10-13] A step that leaves the ticket history alone grows it trivially and keeps every bound.
    pub proof fn lemma_moved_same(pre: RaftState, post: RaftState)
        requires post.gs.tl == pre.gs.tl,
        ensures Self::raw_grows(&pre, &post), Self::bounds_kept(&pre, &post),
    {
    }

    /// [O10-13] Raw growth and kept bounds compose.
    pub proof fn lemma_moved_trans(a: RaftState, b: RaftState, c: RaftState)
        requires Self::raw_grows(&a, &b), Self::bounds_kept(&a, &b), Self::raw_grows(&b, &c), Self::bounds_kept(&b, &c),
        ensures Self::raw_grows(&a, &c), Self::bounds_kept(&a, &c),
    {
        assert forall|rel: Option<IOId>, m: LRaftMessage| #[trigger] tl_owed_by(a.gs.tl@@, rel, m) implies raw_recorded(c.gs.tl@@, m) || tl_owed_by(c.gs.tl@@, rel, m) by {
            assert(raw_recorded(b.gs.tl@@, m) || tl_owed_by(b.gs.tl@@, rel, m));
        }
    }

    /// [O10-13] The same for a suffix recorded as a value: every send of the new segments.
    #[verifier::opaque]
    pub open spec fn extend_sends_bound(pre: RaftState, post: RaftState, l2: Seq<Entry>, hold: Option<IOId>) -> bool {
        &&& hold is None ==> forall|k: int| pre.glog().len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==> raw_recorded(post.gs.tl@@, l2[k]->Send_1)
        &&& forall|k: int| pre.glog().len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==> raw_recorded(post.gs.tl@@, l2[k]->Send_1) || post.owed_by(hold, l2[k]->Send_1)
    }

    /// Settle: record the sends the flushed io releases, close the tickets it covers. The view is unchanged.
    pub fn ghost_settle(&mut self)
        requires old(self).log_ok(),
        ensures
            self.log_ok(),
            self.glog() == old(self).glog(),
            old(self).gcert().is_prefix_of(self.gcert()),
            Self::raw_grows(old(self), self), Self::bounds_kept(old(self), self),
            Self::bounds_kept(old(self), self),
            Self::released(old(self), self),
            self.quiet(),
            self.log_frame(old(self)),
    {
        let ghost tl = self.gs.tl@@;
        let ghost c = self.gc();
        let ghost flushed = self.flushed_now();
        let ghost mut r: TLog = tl;
        proof { r = settle_tickets(tl, c, flushed); }
        proof { self.gs.tl.borrow_mut().update(r, c); } // [A21]
    }

    /// A closed sequential suffix computed as a value (`l2` extends the view): every segment of it
    /// opened as a ticket, its sends held by the host until io `hold` flushes (none: sent at the step);
    /// then the settle.
    pub fn ghost_extend(&mut self, Ghost(l2): Ghost<Seq<Entry>>, Ghost(hold): Ghost<Option<IOId>>)
        requires
            old(self).log_ok(),
            old(self).glog().is_prefix_of(l2),
            layer_disc(l2, old(self).gc()),
            old(self).ext_ok(l2, hold),   // [O12-2]
        ensures
            forall|allowed: Set<(int, LRaftMessage)>| crate::ports::openraft::coupling::segment::recvs_in(l2, old(self).glog().len() as int, allowed)
                ==> #[trigger] crate::ports::openraft::raft_state::RaftState::log_grows_in(old(self), self, allowed), // [O11] the log only grows; [A20-7] its new receipts are the suffix's
            crate::ports::openraft::coupling::segment::recvs_in(l2, old(self).glog().len() as int, Set::empty())
                ==> crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self),
            self.log_ok(),
            self.glog() == l2,
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == replay(l2),
            Self::tick_post(*old(self), *self),
            Self::extend_sends_bound(*old(self), *self, l2, hold),
            self.log_frame(old(self)),
    {
        let ghost tl = self.gs.tl@@;
        let ghost c = self.gc();
        let ghost dep = next_dep(tl, self.dep_now());
        let ghost flushed = self.flushed_now();
        let ghost mut r: TLog = tl;
        proof {
            lemma_next_dep(tl, self.dep_now());
            crate::ports::openraft::coupling::cover::lemma_next_dep_dvl(tl, self.vote.data, self.dep_now());   // [O12-2]
            r = extend_tickets(tl, c, l2, dep, hold, flushed);
        }
        proof { self.gs.tl.borrow_mut().update(r, c); } // [A21]
        proof { reveal(RaftState::extend_sends_bound); reveal(RaftState::tick_post); assert(extend_sends(tl, r, l2, hold)); }
    }

    // -----------------------------------------------------------
    // Segment-level recording: one closed segment per call (the spec step happens at once; its writes are
    // the spec action's, not statement by statement), for the steps whose code is spread over several
    // handlers. The caller proves the coupling before and after.
    // -----------------------------------------------------------

    /// The other fields are unchanged and the ghost state is `g` with the given log.
    pub open spec fn gs_frame(&self, pre: &RaftState, g: GhostState) -> bool {
        &&& *self == (RaftState { gs: self.gs, ..*pre })
        &&& self.gs == (GhostState { tl: self.gs.tl, ..g })
    }

    /// [S8] LFlush to the whole log, if not durable yet: a closed `Tick, Set(DurableLen), Close(Flush)` segment,
    /// or nothing.
    pub fn ghost_flush_all(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).durable_len <= replay(old(self).glog()).log.len(),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self), // [O11] the log only grows
            Self::raw_grows(old(self), self), Self::bounds_kept(old(self), self),   // [O10-13]
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == (LState { durable_len: replay(old(self).glog()).log.len() as int, ..replay(old(self).glog()) }),
            self.gs_frame(old(self), GhostState { durable_g: Ghost(replay(old(self).glog()).log.len() as int), ..old(self).gs }),
            old(self).glog().is_prefix_of(self.glog()),
            old(self).raised() ==> self.raised(),   // [O12-2]
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost n = s.log.len() as int;
        let ghost cond = s.durable_len < n;
        let ghost sets = seq![(LogField::DurableLen, LogValue::VInt(n))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Flush { new_len: n };
        proof {
            if cond {
                assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
                crate::ports::openraft::coupling::segment::lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == LState { durable_len: n, ..s });
                assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
            } else {
                assert(s == (LState { durable_len: n, ..s }));
            }
        }
        self.record_segment_if(Ghost(cond), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { reveal(RaftState::tick_post); }   // [O10-13]
        self.gs.durable_g = Ghost(n);
    }

    /// [LTimeout] The campaign at the spec term `t`: a closed segment `Tick, Set(..)×9, Send(RequestVote),
    /// Close(Timeout)`. The caller owes the action's guards on the replayed state.
    pub fn ghost_campaign(&mut self, Ghost(t): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).role is Follower || replay(old(self).glog()).role is Candidate,
            t > replay(old(self).glog()).current_term,
            replay(old(self).glog()).durable_len == replay(old(self).glog()).log.len(),
            timeout_ok(replay(old(self).glog()), old(self).gc()),
            old(self).raised(),   // [O12-2] the campaign's vote is in place: the accepted io is its io, above every open dependency
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self), // [O11] the log only grows
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == timeout_post(replay(old(self).glog()), old(self).gc(), t),
            self.gs_frame(old(self), GhostState {
                voted_g: Ghost(true), voted_for_g: Ghost(old(self).gc().my_id), votes_g: Ghost(Set::<int>::empty().insert(old(self).gc().my_id)),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()), sent_g: Ghost(0int), accepted_g: Ghost(0int),
                ..old(self).gs
            }),
            old(self).glog().is_prefix_of(self.glog()),
            recorded(self.glog(), request_vote_of(replay(old(self).glog()), old(self).gc(), t)),
            raw_recorded(self.gs.tl@@, request_vote_of(replay(old(self).glog()), old(self).gc(), t)),   // [O10-13] the request leaves at the step: recorded in the raw history
            Self::raw_grows(old(self), self), Self::bounds_kept(old(self), self),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost me = c.my_id;
        let ghost rv = request_vote_of(s, c, t);
        let ghost sets: Seq<(LogField, LogValue)> = seq![
            (LogField::CurrentTerm, LogValue::VInt(t)),
            (LogField::Role, LogValue::VRole(LServerRole::Candidate)),
            (LogField::HasVoted, LogValue::VBool(true)),
            (LogField::VotedFor, LogValue::VInt(me)),
            (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty().insert(me))),
            (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
            (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
            (LogField::Accepted, LogValue::VInt(0)),
            (LogField::SentLen, LogValue::VInt(0)),
        ];
        let ghost sends = seq![(0int, rv)];
        let ghost label = ActionLabel::Timeout;
        proof {
            lemma_campaign_sets(s, c, t);
            crate::ports::openraft::coupling::vote::lemma_send_one((0int, rv));
            assert(LTimeout(s, timeout_post(s, c, t), c, t, seq![rv]));
            assert(segment_ok(s, c, Entry::Tick, sets, sends, label));
        }
        self.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(sends), Ghost(label), Ghost(None));
        proof { reveal(RaftState::sends_bound); reveal(RaftState::tick_post); assert(sends[0] == (0int, rv)); }
        self.gs.voted_g = Ghost(true);
        self.gs.voted_for_g = Ghost(me);
        self.gs.votes_g = Ghost(Set::<int>::empty().insert(me));
        self.gs.reads_g = Ghost(Seq::<LReadReq>::empty());
        self.gs.served_g = Ghost(Set::<int>::empty());
        self.gs.sent_g = Ghost(0int);
        self.gs.accepted_g = Ghost(0int);
    }
}

/// [O10-13] The dependency of a new ticket: the accepted io, or the last open ticket's if that is later
/// (it never is: the accepted io is monotone; the choice keeps the dependencies monotone by construction).
pub open spec fn next_dep(tl: TLog, acc: Option<IOId>) -> Option<IOId> {
    if tl.opens.len() == 0 { acc } else {
        let d = open_at(tl, tl.opens.len() - 1).dep;
        if dep_le(d, acc) { acc } else { d }
    }
}

pub proof fn lemma_dep_le_refl(d: Option<IOId>)
    ensures dep_le(d, d),
{
    if let Some(x) = d { crate::ports::openraft::coupling::tickets::lemma_io_le_refl(x); }
}

pub proof fn lemma_next_dep(tl: TLog, acc: Option<IOId>)
    ensures tl.opens.len() > 0 ==> dep_le(open_at(tl, tl.opens.len() - 1).dep, next_dep(tl, acc)),
{
    if tl.opens.len() > 0 { lemma_dep_le_refl(open_at(tl, tl.opens.len() - 1).dep); }
}

/// [O10-13] A settle's ghost computation: release what the flushed io covers, close the leading tickets it covers.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn settle_tickets(tl: TLog, c: LConstants, flushed: Option<IOId>) -> (r: TLog)
    requires tl_ok(tl, c),
    ensures
        tl_ok(r, c), view(r) == view(tl), cert(tl).is_prefix_of(cert(r)),
        crate::protocol::ghost_log_tickets_bridge::seq_disc::<RaftOrP>(view(r)), crate::protocol::ghost_log_tickets_bridge::canonical::<RaftOrP>(view(r)),
        log_inv(view(r), c), log_wf(view(r)), routed(view(r)), fully_closed(view(r)),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        // released: every ticket whose release io is covered has its sends in the raw history
        forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]]
            0 <= i < tl.opens.len() && releasable(open_at(tl, i).rel, flushed) && 0 <= k < open_at(tl, i).sends.len()
            ==> raw_recorded(r, open_at(tl, i).sends[k].1),
        // settled: nothing closable stays open; released: every covered ticket's sends are recorded
        forall|i: int| 0 <= i < r.opens.len() ==> !releasable((#[trigger] open_at(r, i)).dep, flushed),
        crate::ports::openraft::coupling::tickets::settled_now(r, flushed),
        crate::ports::openraft::coupling::tickets::released_now(r, flushed),
        // a ticket neither released nor closable stays as it was
        forall|j: int| 0 <= j < tl.opens.len() && !releasable((#[trigger] open_at(tl, j)).rel, flushed) && !releasable(open_at(tl, j).dep, flushed)
            ==> exists|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(tl, j),
        // a closable ticket's sends are recorded
        forall|j: int, k: int| #![trigger open_at(tl, j).sends[k]] 0 <= j < tl.opens.len() && releasable(open_at(tl, j).dep, flushed) && 0 <= k < open_at(tl, j).sends.len()
            ==> raw_recorded(r, open_at(tl, j).sends[k].1),
        tl_bounds_kept(tl, r),
        crate::ports::openraft::coupling::kept::outs_stay(tl, r),   // [O13-6]
        crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) ==> crate::ports::openraft::coupling::ahead::ahead_ok(r, c),   // [O12]
        forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #[trigger] crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) ==> crate::ports::openraft::coupling::cover::cover_ok(r, v, acc),   // [O12-2]
        forall|v: crate::ports::openraft::type_config::alias::VoteOf| #[trigger] crate::ports::openraft::coupling::cover::all_below(tl, v) ==> crate::ports::openraft::coupling::cover::all_below(r, v),
        forall|d: Option<IOId>| #[trigger] crate::ports::openraft::coupling::cover::flat(tl, d) ==> crate::ports::openraft::coupling::cover::flat(r, d),
        crate::ports::openraft::coupling::keep::keep_ok(tl) ==> crate::ports::openraft::coupling::keep::keep_ok(r),   // [O12-3]
        // [O12-2] every ticket still open was open, with its group and its mark
        forall|i: int| 0 <= i < r.opens.len() ==> exists|j: int| 0 <= j < tl.opens.len()
            && crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(tl, j)) == crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r, i)) && open_at(tl, j).early == open_at(r, i).early,
{
    let r1 = crate::ports::openraft::coupling::tickets::tl_release_from(tl, c, flushed, 0);
    let n = settle_count(r1, flushed);
    lemma_settle_count(r1, flushed);
    let r = tl_close_upto(r1, c, n);
    lemma_view_ok(r, c);
    crate::ports::openraft::coupling::tickets::lemma_fold_ok(r1, c, n);
    assert forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]]
        0 <= i < tl.opens.len() && releasable(open_at(tl, i).rel, flushed) && 0 <= k < open_at(tl, i).sends.len()
        implies raw_recorded(r, open_at(tl, i).sends[k].1) by {
        assert(open_at(r1, i).sent is Some);
        assert(open_at(r1, i).sends == open_at(tl, i).sends);
        crate::ports::openraft::coupling::tickets::lemma_sent_recorded(r1, c, i, k);
    }
    lemma_settle_all(r1, flushed);
    assert forall|i: int| 0 <= i < r.opens.len() implies !releasable((#[trigger] open_at(r, i)).dep, flushed) by {
        assert(open_at(r, i) == open_at(r1, i + n));
    }
    assert forall|i: int| 0 <= i < r.opens.len() && releasable((#[trigger] open_at(r, i)).rel, flushed) implies open_at(r, i).sent is Some by {
        assert(open_at(r, i) == open_at(r1, i + n));
        assert(open_at(r1, i + n).rel == open_at(tl, i + n).rel);
    }
    assert forall|j: int| 0 <= j < tl.opens.len() && !releasable((#[trigger] open_at(tl, j)).rel, flushed) && !releasable(open_at(tl, j).dep, flushed)
        implies exists|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(tl, j) by {
        assert(open_at(r1, j) == open_at(tl, j));
        assert(j >= n);
        assert(open_at(r, j - n) == open_at(r1, j));
    }
    assert forall|j: int, k: int| #![trigger open_at(tl, j).sends[k]] 0 <= j < tl.opens.len() && releasable(open_at(tl, j).dep, flushed) && 0 <= k < open_at(tl, j).sends.len()
        implies raw_recorded(r, open_at(tl, j).sends[k].1) by {
        assert(j < n);
        assert(open_at(r1, j).sends == open_at(tl, j).sends);
    }
    assert forall|rel: Option<IOId>, m: LRaftMessage| tl_owed_by(tl, rel, m) implies raw_recorded(r, m) || tl_owed_by(r, rel, m) by {
        let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).rel == rel && open_at(tl, j).sent is None && send_msgs(open_at(tl, j).sends).contains(m);
        let q = choose|q: int| 0 <= q < send_msgs(open_at(tl, j).sends).len() && send_msgs(open_at(tl, j).sends)[q] == m;
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_len(open_at(tl, j).sends);
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_member(open_at(tl, j).sends, q);
        if releasable(open_at(tl, j).rel, flushed) || releasable(open_at(tl, j).dep, flushed) {
            assert(raw_recorded(r, open_at(tl, j).sends[q].1));
        } else {
            let i = choose|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(tl, j);
            assert(tl_owed_by(r, rel, m));
        }
    }
    if crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) {   // [O12] across the release, then the close of the covered prefix
        crate::ports::openraft::coupling::ahead::lemma_ahead_ok_parts(tl, c);
        crate::ports::openraft::coupling::ahead::lemma_ahead_ok_settle(tl, r1, r, c, flushed, n);
    }
    assert forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #[trigger] crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)
        implies crate::ports::openraft::coupling::cover::cover_ok(r, v, acc) by {   // [O12-2] the same two moves
        crate::ports::openraft::coupling::cover::lemma_cover_settle(tl, r1, r, n, v, acc);
    }
    assert forall|v: crate::ports::openraft::type_config::alias::VoteOf| #[trigger] crate::ports::openraft::coupling::cover::all_below(tl, v) implies crate::ports::openraft::coupling::cover::all_below(r, v) by {
        crate::ports::openraft::coupling::cover::lemma_all_below_settle(tl, r1, r, n, v);
    }
    assert forall|d: Option<IOId>| #[trigger] crate::ports::openraft::coupling::cover::flat(tl, d) implies crate::ports::openraft::coupling::cover::flat(r, d) by {
        crate::ports::openraft::coupling::cover::lemma_flat_settle(tl, r1, r, n, d);
    }
    if crate::ports::openraft::coupling::keep::keep_ok(tl) {   // [O12-3]
        assert forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some implies open_at(r1, j).sent is Some by {}
        crate::ports::openraft::coupling::keep::lemma_keep_settle(tl, r1, r, n);
    }
    assert(crate::ports::openraft::coupling::kept::outs_stay(tl, r)) by {   // [O13-6] the release keeps the tickets, the close certifies the leading ones
        assert forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some implies open_at(r1, j).sent is Some by {}
        assert(crate::ports::openraft::coupling::keep::front_out(tl, r1));
        crate::ports::openraft::coupling::kept::lemma_outs_settle(tl, r1, r, c, n);
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies exists|j: int| 0 <= j < tl.opens.len()
        && crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(tl, j)) == crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r, i)) && open_at(tl, j).early == open_at(r, i).early by {
        assert(open_at(r, i) == open_at(r1, i + n));
        assert(crate::ports::openraft::coupling::tickets::grp(open_at(r1, i + n)) == crate::ports::openraft::coupling::tickets::grp(open_at(tl, i + n)) && open_at(r1, i + n).early == open_at(tl, i + n).early);
        assert(crate::ports::openraft::coupling::tickets::grp(open_at(tl, i + n)) == crate::ports::openraft::coupling::tickets::grp(open_at(r, i)));
    }
    r
}

/// [O10-13] The message is owed by an open ticket on `rel` whose sends are not recorded yet.
pub open spec fn tl_owed_by(tl: TLog, rel: Option<IOId>, m: LRaftMessage) -> bool {
    exists|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).rel == rel && open_at(tl, i).sent is None && send_msgs(open_at(tl, i).sends).contains(m)
}

/// [O10-13] What was owed is raw-recorded or still owed, on the same io.
pub open spec fn tl_bounds_kept(tl: TLog, r: TLog) -> bool {
    forall|rel: Option<IOId>, m: LRaftMessage| #[trigger] tl_owed_by(tl, rel, m) ==> raw_recorded(r, m) || tl_owed_by(r, rel, m)
}

/// With monotone dependencies, the leading closable prefix is every closable ticket.
pub proof fn lemma_settle_all(tl: TLog, flushed: Option<IOId>)
    requires crate::ports::openraft::coupling::tickets::deps_mono(tl),
    ensures forall|j: int| 0 <= j < tl.opens.len() && releasable((#[trigger] open_at(tl, j)).dep, flushed) ==> j < settle_count(tl, flushed),
{
    lemma_settle_count(tl, flushed);
    let n = settle_count(tl, flushed);
    assert forall|j: int| 0 <= j < tl.opens.len() && releasable((#[trigger] open_at(tl, j)).dep, flushed) implies j < n by {
        if j >= n {
            assert(n < tl.opens.len());
            assert(!releasable(open_at(tl, n).dep, flushed));
            if j > n {
                assert(dep_le(open_at(tl, n).dep, open_at(tl, j).dep));
                crate::ports::openraft::coupling::tickets::lemma_releasable_below(open_at(tl, n).dep, open_at(tl, j).dep, flushed);
            }
        }
    }
}

/// [O10-13] `ghost_extend`'s ghost computation: open the suffix's segments as tickets, then settle.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn extend_tickets(tl: TLog, c: LConstants, l2: Seq<Entry>, dep: Option<IOId>, rel: Option<IOId>, flushed: Option<IOId>) -> (r: TLog)
    requires
        tl_ok(tl, c), view(tl).is_prefix_of(l2), layer_disc(l2, c),
        tl.opens.len() > 0 ==> dep_le(open_at(tl, tl.opens.len() - 1).dep, dep),
    ensures
        tl_ok(r, c), view(r) == l2,
        crate::protocol::ghost_log_tickets_bridge::seq_disc::<RaftOrP>(view(r)), crate::protocol::ghost_log_tickets_bridge::canonical::<RaftOrP>(view(r)),
        log_inv(view(r), c), log_wf(view(r)), routed(view(r)), fully_closed(view(r)),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        cert(tl).is_prefix_of(cert(r)),
        forall|i: int| 0 <= i < r.opens.len() ==> !releasable((#[trigger] open_at(r, i)).dep, flushed),
        crate::ports::openraft::coupling::tickets::settled_now(r, flushed), crate::ports::openraft::coupling::tickets::released_now(r, flushed),
        extend_sends(tl, r, l2, rel),
        tl_bounds_kept(tl, r),
        crate::ports::openraft::coupling::kept::outs_stay(tl, r),   // [O13-6]
        crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) ==> crate::ports::openraft::coupling::ahead::ahead_ok(r, c),   // [O12]
        // [O12-3] what a restart may keep
        crate::ports::openraft::coupling::keep::keep_ok(tl) && (rel is None ==> !(replay(view(tl)).role is Follower)) && (rel is Some ==> replay(l2).role is Follower)
            ==> crate::ports::openraft::coupling::keep::keep_ok(r),
        // [O12-2] the coverage invariant, when the suffix keeps the term
        forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
            crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::cover::dvl(dep, v)
            && replay(l2).current_term == replay(view(tl)).current_term && crate::ports::openraft::coupling::tickets::dep_le(dep, acc)
            ==> crate::ports::openraft::coupling::cover::cover_ok(r, v, acc),
{
    let r1 = tl_extend(tl, c, l2, dep, rel);
    if crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) { crate::ports::openraft::coupling::ahead::lemma_ahead_opened(tl, r1, c); }
    if crate::ports::openraft::coupling::keep::keep_ok(tl) && (rel is None ==> !(replay(view(tl)).role is Follower)) && (rel is Some ==> replay(l2).role is Follower) {   // [O12-3]
        assert(crate::ports::openraft::coupling::cover::front_kept(tl, r1)) by {
            assert forall|i: int| 0 <= i < tl.opens.len() implies crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r1, i)) == crate::ports::openraft::coupling::tickets::grp(open_at(tl, i))
                && open_at(r1, i).dep == open_at(tl, i).dep && open_at(r1, i).rel == open_at(tl, i).rel by { assert(r1.opens[i] == tl.opens[i]); }
        }
        assert forall|i: int| 0 <= i < tl.opens.len() implies (#[trigger] open_at(r1, i)).sent == open_at(tl, i).sent by { assert(r1.opens[i] == tl.opens[i]); }
        crate::ports::openraft::coupling::keep::lemma_keep_extended(tl, r1, rel);
    }
    assert forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
        crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::cover::dvl(dep, v)
        && replay(l2).current_term == replay(view(tl)).current_term && crate::ports::openraft::coupling::tickets::dep_le(dep, acc)
        implies crate::ports::openraft::coupling::cover::cover_ok(r1, v, acc) by {
        crate::ports::openraft::coupling::cover::lemma_cover_extended(tl, r1, c, v, acc, dep, rel);
    }
    let r = settle_tickets(r1, c, flushed);
    lemma_extend_sends(tl, r1, r, l2, rel, flushed);
    assert(crate::ports::openraft::coupling::kept::outs_stay(tl, r)) by {   // [O13-6] the open keeps the old tickets, then the settle
        assert forall|i: int| 0 <= i < tl.opens.len() implies crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r1, i)) == crate::ports::openraft::coupling::tickets::grp(open_at(tl, i))
            && open_at(r1, i).dep == open_at(tl, i).dep && open_at(r1, i).rel == open_at(tl, i).rel && r1.opens[i] == tl.opens[i] && open_at(r1, i).sent == open_at(tl, i).sent by { assert(r1.opens[i] == tl.opens[i]); }
        assert(crate::ports::openraft::coupling::keep::front_out(tl, r1));
        crate::ports::openraft::coupling::kept::lemma_outs_front(tl, r1);
    }
    // the old tickets are unchanged by the open, then kept by the settle
    assert forall|rl: Option<IOId>, m: LRaftMessage| #[trigger] tl_owed_by(tl, rl, m) implies raw_recorded(r, m) || tl_owed_by(r, rl, m) by {
        let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).rel == rl && open_at(tl, j).sent is None && send_msgs(open_at(tl, j).sends).contains(m);
        assert(open_at(r1, j) == open_at(tl, j));
        assert(tl_owed_by(r1, rl, m));
    }
    r
}

/// [O10-13] Every send of the new segments is raw-recorded, or owed by an open ticket on `rel` (and
/// raw-recorded when the host sends at the step).
pub open spec fn extend_sends(tl: TLog, r: TLog, l2: Seq<Entry>, rel: Option<IOId>) -> bool {
    &&& rel is None ==> forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==> raw_recorded(r, l2[k]->Send_1)
    &&& forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==>
        raw_recorded(r, l2[k]->Send_1) || (exists|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).rel == rel && open_at(r, i).sent is None && send_msgs(open_at(r, i).sends).contains(l2[k]->Send_1))
}

/// [O10-13] The sends after the open (`tl_extend`) and the settle (`settle_tickets`), from those operations' facts.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_extend_sends(tl: TLog, r1: TLog, r: TLog, l2: Seq<Entry>, rel: Option<IOId>, flushed: Option<IOId>)
    requires
        forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==>
            exists|i: int| tl.opens.len() <= i < r1.opens.len() && send_msgs((#[trigger] open_at(r1, i)).sends).contains(l2[k]->Send_1),
        forall|i: int| tl.opens.len() <= i < r1.opens.len() ==> (#[trigger] open_at(r1, i)).rel == rel && open_at(r1, i).sent is None,
        forall|i: int, k: int| #![trigger open_at(r1, i).sends[k]]
            0 <= i < r1.opens.len() && releasable(open_at(r1, i).rel, flushed) && 0 <= k < open_at(r1, i).sends.len()
            ==> raw_recorded(r, open_at(r1, i).sends[k].1),
        // a ticket not released and not closed stays, owed
        forall|j: int| 0 <= j < r1.opens.len() && !releasable((#[trigger] open_at(r1, j)).rel, flushed) && !releasable(open_at(r1, j).dep, flushed)
            ==> exists|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(r1, j),
        // a ticket closed had its sends recorded
        forall|j: int, k: int| #![trigger open_at(r1, j).sends[k]] 0 <= j < r1.opens.len() && releasable(open_at(r1, j).dep, flushed) && 0 <= k < open_at(r1, j).sends.len()
            ==> raw_recorded(r, open_at(r1, j).sends[k].1),
    ensures extend_sends(tl, r, l2, rel),
{
    assert forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send implies
        raw_recorded(r, l2[k]->Send_1) || (exists|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).rel == rel && open_at(r, i).sent is None && send_msgs(open_at(r, i).sends).contains(l2[k]->Send_1)) by {
        let m = l2[k]->Send_1;
        let j = choose|j: int| tl.opens.len() <= j < r1.opens.len() && send_msgs((#[trigger] open_at(r1, j)).sends).contains(m);
        let q = choose|q: int| 0 <= q < send_msgs(open_at(r1, j).sends).len() && send_msgs(open_at(r1, j).sends)[q] == m;
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_len(open_at(r1, j).sends);
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_member(open_at(r1, j).sends, q);
        if releasable(open_at(r1, j).rel, flushed) || releasable(open_at(r1, j).dep, flushed) {
            assert(raw_recorded(r, open_at(r1, j).sends[q].1));
        } else {
            let i = choose|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(r1, j);
            assert(open_at(r, i).rel == rel && open_at(r, i).sent is None && send_msgs(open_at(r, i).sends).contains(m));
        }
    }
    assert forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send && rel is None implies raw_recorded(r, l2[k]->Send_1) by {
        let m = l2[k]->Send_1;
        let j = choose|j: int| tl.opens.len() <= j < r1.opens.len() && send_msgs((#[trigger] open_at(r1, j)).sends).contains(m);
        let q = choose|q: int| 0 <= q < send_msgs(open_at(r1, j).sends).len() && send_msgs(open_at(r1, j).sends)[q] == m;
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_len(open_at(r1, j).sends);
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_member(open_at(r1, j).sends, q);
        assert(releasable(open_at(r1, j).rel, flushed));
        assert(raw_recorded(r, open_at(r1, j).sends[q].1));
    }
}

/// [O10-13] The campaign's writes, as a list, take the state to `timeout_post`.
pub proof fn lemma_campaign_sets(s: LState, c: LConstants, t: int)
    ensures ({
        let me = c.my_id;
        let sets: Seq<(LogField, LogValue)> = seq![
            (LogField::CurrentTerm, LogValue::VInt(t)),
            (LogField::Role, LogValue::VRole(LServerRole::Candidate)),
            (LogField::HasVoted, LogValue::VBool(true)),
            (LogField::VotedFor, LogValue::VInt(me)),
            (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty().insert(me))),
            (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
            (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
            (LogField::Accepted, LogValue::VInt(0)),
            (LogField::SentLen, LogValue::VInt(0)),
        ];
        apply_sets(s, sets) == timeout_post(s, c, t)
    }),
{
    let me = c.my_id;
    let q: Seq<(LogField, LogValue)> = seq![
        (LogField::CurrentTerm, LogValue::VInt(t)),
        (LogField::Role, LogValue::VRole(LServerRole::Candidate)),
        (LogField::HasVoted, LogValue::VBool(true)),
        (LogField::VotedFor, LogValue::VInt(me)),
        (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty().insert(me))),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(0)),
        (LogField::SentLen, LogValue::VInt(0)),
    ];
    assert(q.take(9) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
    crate::ports::openraft::coupling::segment::lemma_apply_sets_empty(s);
    let a1 = apply_sets(s, q.take(1));
    let a2 = apply_sets(s, q.take(2));
    let a3 = apply_sets(s, q.take(3));
    let a4 = apply_sets(s, q.take(4));
    let a5 = apply_sets(s, q.take(5));
    let a6 = apply_sets(s, q.take(6));
    let a7 = apply_sets(s, q.take(7));
    let a8 = apply_sets(s, q.take(8));
    let a9 = apply_sets(s, q.take(9));
    assert(a1 == LState { current_term: t, ..s });
    assert(a2 == LState { role: LServerRole::Candidate, ..a1 });
    assert(a3 == LState { has_voted: true, ..a2 });
    assert(a4 == LState { voted_for: me, ..a3 });
    assert(a5 == LState { votes_granted: Set::<int>::empty().insert(me), ..a4 });
    assert(a6 == LState { pending_reads: Seq::<LReadReq>::empty(), ..a5 });
    assert(a7 == LState { served_ctxs: Set::<int>::empty(), ..a6 });
    assert(a8 == LState { accepted: 0int, ..a7 });
    assert(a9 == LState { sent_len: 0int, ..a8 });
}

/// The open tickets from `i` on that the flushed io releases, while it releases them.
pub open spec fn count_from(tl: TLog, flushed: Option<IOId>, i: int) -> int
    decreases tl.opens.len() - i,
{
    if i < 0 || i >= tl.opens.len() || !releasable(open_at(tl, i).dep, flushed) { i } else { count_from(tl, flushed, i + 1) }
}

/// How many leading open tickets the flushed io releases.
pub open spec fn settle_count(tl: TLog, flushed: Option<IOId>) -> int { count_from(tl, flushed, 0) }

pub proof fn lemma_count_from(tl: TLog, flushed: Option<IOId>, i: int)
    requires 0 <= i <= tl.opens.len(),
    ensures
        i <= count_from(tl, flushed, i) <= tl.opens.len(),
        forall|j: int| i <= j < count_from(tl, flushed, i) ==> releasable((#[trigger] open_at(tl, j)).dep, flushed),
        count_from(tl, flushed, i) < tl.opens.len() ==> !releasable(open_at(tl, count_from(tl, flushed, i)).dep, flushed),
    decreases tl.opens.len() - i,
{
    if i < tl.opens.len() && releasable(open_at(tl, i).dep, flushed) { lemma_count_from(tl, flushed, i + 1); }
}

pub proof fn lemma_settle_count(tl: TLog, flushed: Option<IOId>)
    ensures
        0 <= settle_count(tl, flushed) <= tl.opens.len(),
        forall|j: int| 0 <= j < settle_count(tl, flushed) ==> releasable((#[trigger] open_at(tl, j)).dep, flushed),
        settle_count(tl, flushed) < tl.opens.len() ==> !releasable(open_at(tl, settle_count(tl, flushed)).dep, flushed),
{
    lemma_count_from(tl, flushed, 0);
}

/// E1: a message is in the ghost log as a send.
pub open spec fn recorded(log: Seq<Entry>, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] is Send && log[k]->Send_1 == m
}

/// [O10-13] A send of `m` at or past position `lo`: what a step's new segments record.
pub open spec fn recorded_from(log: Seq<Entry>, lo: int, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] lo <= k < log.len() && log[k] is Send && log[k]->Send_1 == m
}

/// [O10-13] `recorded` is membership of the log's sends.
pub proof fn lemma_recorded_sends_of(log: Seq<Entry>, m: LRaftMessage)
    ensures recorded(log, m) <==> crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log).contains(m),
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        let e = log.last();
        assert(log =~= d.push(e));
        lemma_recorded_sends_of(d, m);
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<RaftOrP>(d, e);
        let sd = crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(d);
        if recorded(log, m) {
            let k = choose|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] is Send && log[k]->Send_1 == m;
            if k < d.len() { assert(d[k] == log[k]); assert(recorded(d, m)); let q = choose|q: int| 0 <= q < sd.len() && sd[q] == m; assert(crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log)[q] == m); }
            else { assert(crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log)[sd.len() as int] == m); }
        }
        if crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log).contains(m) {
            let q = choose|q: int| 0 <= q < crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log).len() && crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(log)[q] == m;
            if e is Send && q == sd.len() { assert(log[log.len() - 1] is Send && log[log.len() - 1]->Send_1 == m); }
            else { assert(sd[q] == m); assert(recorded(d, m)); let k = choose|k: int| #![trigger d[k]] 0 <= k < d.len() && d[k] is Send && d[k]->Send_1 == m; assert(log[k] == d[k]); }
        }
    } else {
        if recorded(log, m) { let k = choose|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] is Send && log[k]->Send_1 == m; }
    }
}

/// A recorded message stays recorded as the log grows.
pub proof fn lemma_recorded_prefix(l1: Seq<Entry>, l2: Seq<Entry>, m: LRaftMessage)
    requires recorded(l1, m), l1.is_prefix_of(l2),
    ensures recorded(l2, m),
{
    let k = choose|k: int| #![trigger l1[k]] 0 <= k < l1.len() && l1[k] is Send && l1[k]->Send_1 == m;
    assert(l2[k] == l1[k]);
}

/// The spec term of the last entry of a log (0 for the empty log).
pub open spec fn last_term(log: Seq<LLogEntry>) -> int {
    if log.len() == 0 { 0 } else { log[log.len() - 1].term }
}

/// LTimeout's request.
pub open spec fn request_vote_of(s: LState, c: LConstants, t: int) -> LRaftMessage {
    LRaftMessage::RequestVote { term: t, candidate: c.my_id, last_log_index: s.log.len() as int, last_log_term: last_term(s.log) }
}

/// LTimeout's post-state.
pub open spec fn timeout_post(s: LState, c: LConstants, t: int) -> LState {
    LState {
        current_term: t,
        role: LServerRole::Candidate,
        has_voted: true,
        voted_for: c.my_id,
        votes_granted: Set::<int>::empty().insert(c.my_id),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        accepted: 0int,
        sent_len: 0int,
        ..s
    }
}


/// [StateMatch 1a] `gview`'s eleven mirrored fields (`view.rs`), as facts the solver has at every `gview`: without them
/// a quantifier of a predicate (its trigger on `s.pending_reads[j]`, `s` a state's `gview()`) does not fire on the
/// mirrors' terms. Here, not in `view.rs`, so that the modules that use it can broadcast it without a cycle.
pub broadcast proof fn lemma_gview(st: RaftState)
    ensures
        (#[trigger] st.gview()).log == st.gs.log_g@ && st.gview().has_voted == st.gs.voted_g@
            && st.gview().voted_for == st.gs.voted_for_g@ && st.gview().votes_granted == st.gs.votes_g@
            && st.gview().match_index == st.gs.match_g@ && st.gview().next_index == st.gs.next_g@
            && st.gview().pending_reads == st.gs.reads_g@ && st.gview().served_ctxs == st.gs.served_g@
            && st.gview().accepted == st.gs.accepted_g@ && st.gview().durable_len == st.gs.durable_g@
            && st.gview().sent_len == st.gs.sent_g@,
{
}

} // verus!

// Ghost state is invisible to the code: it prints as a marker and never makes two states differ.
impl std::fmt::Debug for GhostState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("GhostState")
    }
}

// [A21] The ticket history's handle is linear, so the ghost state is not `Copy`; `RaftState`'s derived `Clone`
// (unverified code: tests, metrics) gets erased fields.
impl Clone for GhostState {
    fn clone(&self) -> Self {
        GhostState {
            tl: Tracked::assume_new(), c: Ghost::assume_new(), universe: Ghost::assume_new(), log_g: Ghost::assume_new(),
            voted_g: Ghost::assume_new(), voted_for_g: Ghost::assume_new(), votes_g: Ghost::assume_new(), match_g: Ghost::assume_new(),
            next_g: Ghost::assume_new(), durable_g: Ghost::assume_new(), sent_g: Ghost::assume_new(), accepted_g: Ghost::assume_new(),
            reads_g: Ghost::assume_new(), served_g: Ghost::assume_new(), next_ctx_g: Ghost::assume_new(), rkeys_g: Ghost::assume_new(),
        }
    }
}

impl PartialEq for GhostState {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for GhostState {}
