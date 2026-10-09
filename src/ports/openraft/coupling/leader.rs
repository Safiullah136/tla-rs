//! [O4-3] The leader path's recording: the leader appends a batch of entries, one `LClientRequest` per entry.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::LClientRequest;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::quorum_set::VecProgressEntry;
use crate::ports::openraft::engine::Engine;

verus! {

/// The spec value of an entry's payload (an uninterpreted view: the spec compares values, never reads them; a
/// membership payload reads as a value with no configuration change, the static gate).
pub uninterp spec fn payload_value(p: PayloadOf) -> int;

/// The spec entries of a leader's batch at spec term `t`.
pub open spec fn batch_entries(t: int, payloads: Seq<PayloadOf>) -> Seq<LLogEntry> {
    payloads.map_values(|p: PayloadOf| LLogEntry { term: t, value: payload_value(p), change: LConfChange::NoChange })
}

/// The writes of the `k`-th client request on the log `base`: the log grown by the entry, the accepted prefix to it.
pub open spec fn cr_sets(base: Seq<LLogEntry>, es: Seq<LLogEntry>, k: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::RaftLog, LogValue::VLog(base + es.take(k + 1))),
        (LogField::Accepted, LogValue::VInt(base.len() + k + 1)),
    ]
}

/// The ghost log after the client requests of `es`, one closed segment each.
pub open spec fn cr_log(l: Seq<Entry>, base: Seq<LLogEntry>, es: Seq<LLogEntry>) -> Seq<Entry>
    decreases es.len(),
{
    if es.len() == 0 { l } else {
        segment(cr_log(l, base, es.drop_last()), Entry::Tick, cr_sets(base, es, es.len() - 1), Seq::<(int, LRaftMessage)>::empty(),
            ActionLabel::ClientRequest { value: es.last().value })
    }
}

/// The state after the client requests.
pub open spec fn cr_post(s: LState, es: Seq<LLogEntry>) -> LState {
    if es.len() == 0 { s } else { LState { log: s.log + es, accepted: (s.log.len() + es.len()) as int, ..s } }
}

pub proof fn lemma_cr_sets(s: LState, base: Seq<LLogEntry>, es: Seq<LLogEntry>, k: int)
    ensures apply_sets(s, cr_sets(base, es, k)) == (LState { log: base + es.take(k + 1), accepted: base.len() + k + 1, ..s }),
{
    let q = cr_sets(base, es, k);
    assert(q.take(2) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
}

/// The client requests keep the log layer's invariant and replay to the grown log.
pub proof fn lemma_client_requests(l: Seq<Entry>, es: Seq<LLogEntry>, c: LConstants)
    requires
        crate::protocol::RaftOR::ghost_log::log_inv(l, c),
        crate::protocol::RaftOR::ghost_log::wf(l),
        crate::protocol::RaftOR::ghost_log::routed(l),
        fully_closed(l),
        replay(l).role is Leader,
        forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == replay(l).current_term && es[k].change is NoChange,
    ensures
        crate::protocol::RaftOR::ghost_log::log_inv(cr_log(l, replay(l).log, es), c),
        crate::protocol::RaftOR::ghost_log::wf(cr_log(l, replay(l).log, es)),
        crate::protocol::RaftOR::ghost_log::routed(cr_log(l, replay(l).log, es)),
        fully_closed(cr_log(l, replay(l).log, es)),
        replay(cr_log(l, replay(l).log, es)) == cr_post(replay(l), es),
        l.is_prefix_of(cr_log(l, replay(l).log, es)),
    decreases es.len(),
{
    let base = replay(l).log;
    if es.len() == 0 {
        lemma_prefix_refl(l);
    } else {
        let d = es.drop_last();
        assert forall|k: int| #![trigger d[k]] 0 <= k < d.len() implies d[k].term == replay(l).current_term && d[k].change is NoChange by {
            assert(d[k] == es[k]);
        }
        lemma_client_requests(l, d, c);
        let lp = cr_log(l, base, d);
        let sp = replay(lp);
        let k = es.len() - 1;
        let sets = cr_sets(base, es, k);
        let label = ActionLabel::ClientRequest { value: es.last().value };
        lemma_cr_sets(sp, base, es, k);
        lemma_apply_sets_empty(sp);
        assert(base + es.take(k + 1) =~= (base + d).push(es.last()));
        assert(d.len() == 0 ==> base + d =~= base);
        assert(sp.log == base + d);
        assert(es.last() == (LLogEntry { term: sp.current_term, value: es.last().value, change: LConfChange::NoChange }));
        assert(LClientRequest(sp, apply_sets(sp, sets), c, es.last().value, send_msgs(Seq::<(int, LRaftMessage)>::empty())));
        assert(segment_ok(sp, c, Entry::Tick, sets, Seq::<(int, LRaftMessage)>::empty(), label));
        lemma_segment(lp, Entry::Tick, sets, Seq::<(int, LRaftMessage)>::empty(), label, c);
        lemma_prefix_trans(l, lp, cr_log(l, base, es));
        assert(base + es =~= base + es.take(k + 1));
    }
}

impl RaftState {
    /// [O4-3] The leader's batch: one `LClientRequest` per entry, and the shadow log grown by the entries.
    pub fn record_client_requests(&mut self, Ghost(es): Ghost<Seq<LLogEntry>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).role is Leader,
            forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == replay(old(self).glog()).current_term && es[k].change is NoChange,
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == cr_post(replay(old(self).glog()), es),
            old(self).glog().is_prefix_of(self.glog()),
            *self == (RaftState { gs: GhostState {
                log: self.gs.log,
                log_g: Ghost(old(self).gs.log_g@ + es),
                accepted_g: Ghost(if es.len() == 0 { old(self).gs.accepted_g@ } else { (old(self).gs.log_g@.len() + es.len()) as int }),
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.gs.log@;
        proof { lemma_client_requests(l, es, self.gc()); }
        self.gs.log = Ghost(cr_log(l, replay(l).log, es));
        self.gs.log_g = Ghost(self.gs.log_g@ + es);
        self.gs.accepted_g = Ghost(if es.len() == 0 { self.gs.accepted_g@ } else { self.gs.log_g@.len() as int });
    }
}


impl Engine {
    /// [O4-3] A leader's batch of `k` entries keeps the invariant: the log ids grew by the batch at the leader's
    /// id (`leader_append_entries`), the shadow log by the batch's spec entries (`record_client_requests`), and no
    /// message was output.
    pub(crate) proof fn lemma_append_coupled(&self, post: Engine, es: Seq<LLogEntry>)
        requires
            self.inv_g(),
            self.state.log_ids.wf(),   // [O4-5]
            self.leader is Some,
            self.candidate is None,
            replay(self.state.glog()).role is Leader,
            post.wf(),
            post.leader is Some,
            post.candidate is None,
            post.config.id == self.config.id,
            post.state.vote.data.leader_id == self.state.vote.data.leader_id,
            post.state.io_state.apply_progress == self.state.io_state.apply_progress,
            post.state.snapshot_meta == self.state.snapshot_meta, post.state.purge_upto == self.state.purge_upto,   // [O4-5]
            post.state.io_state.cluster_committed == self.state.io_state.cluster_committed,   // [O4-4 (d)]
            post.state.lead_io_ok(),   // [O4-4 (d)]
            // the extension of the log ids (`leader_append_entries`)
            post.state.log_ids.purged == self.state.log_ids.purged,
            self.state.log_ids.last_spec() is Some,
            post.state.log_ids.last_index_view() == self.state.log_ids.last_index_view() + es.len(),
            post.state.log_ids.keeps_leaders(self.state.log_ids),
            post.state.log_ids.at_view(0) == self.state.log_ids.at_view(0),   // [O4-4]
            post.state.log_ids.new_range_at(self.state.log_ids.last_index_view(), post.state.log_ids.last_index_view(), self.state.vote.data.leader_id),
            post.state.log_ids.last_spec() is Some && post.state.log_ids.last_spec().unwrap().leader_id == self.state.vote.data.leader_id,
            // the recording
            es.len() >= 1,
            forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == replay(self.state.glog()).current_term && es[k].change is NoChange,
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            replay(post.state.glog()) == (LState { sent_len: post.state.gs.sent_g@, ..cr_post(replay(self.state.glog()), es) }),
            self.state.glog().is_prefix_of(post.state.glog()),
            post.state.gs == (GhostState { log: post.state.gs.log, log_g: Ghost(self.state.gs.log_g@ + es),
                accepted_g: Ghost(if es.len() == 0 { self.state.gs.accepted_g@ } else { (self.state.gs.log_g@.len() + es.len()) as int }),
                sent_g: post.state.gs.sent_g, ..self.state.gs }),
            // the eager sends after the batch (§2.7)
            crate::ports::openraft::coupling::sends::sends_ok(post.state.glog(), post.state.gc()),
            out_frame(self.output, post.output),
            post.leader.unwrap().progress.same_values(self.leader.unwrap().progress),   // [O4-3] the leader's progress is kept
            post.leader.unwrap().noop_log_id == self.leader.unwrap().noop_log_id,   // [O4-7]
            post.leader.unwrap().clock_progress == self.leader.unwrap().clock_progress,   // [O4-7] the read clock
            crate::ports::openraft::coupling::member::mem_frame(self.state.membership_state, post.state.membership_state),   // [O8-3]
        ensures
            post.inv(),
    {
        assert forall|p: int| #![trigger post.state.gs.log_g@[p]] 0 <= p < post.state.gs.log_g@.len() implies post.state.gs.log_g@[p].change is NoChange by {   // [O8-3]
            if p < self.state.gs.log_g@.len() { assert(post.state.gs.log_g@[p] == self.state.gs.log_g@[p]); }
            else { assert(post.state.gs.log_g@[p] == es[p - self.state.gs.log_g@.len()]); }
        }
        assert forall|p: int| #![trigger post.state.gs.log_g@[p]] 0 <= p < self.state.gs.log_g@.len() implies post.state.gs.log_g@[p] == self.state.gs.log_g@[p] by {}
        RaftState::lemma_mem_keep(self.state, post.state);   // [O8-3d]
        let ghost nn = self.leader.unwrap().noop_log_id.index as int;   // [O4-7] the blank entry is in the grown log
        if nn <= self.state.gs.log_g@.len() {
            assert((self.state.gs.log_g@ + es)[nn - 1] == self.state.gs.log_g@[nn - 1]);
        } else {
            assert((self.state.gs.log_g@ + es)[nn - 1] == es[0]);
        }
        assert(post.leader.unwrap().progress.voter_count <= post.leader.unwrap().progress.entries.len()) by { reveal(Engine::wf); reveal(Engine::leader_wf); }
        assert forall|j: int| #![trigger post.leader.unwrap().progress.entries@[j]]
            0 <= j < post.leader.unwrap().progress.voter_count && post.leader.unwrap().progress.entries@[j].matching is Some
            implies post.state.lid_in(post.leader.unwrap().progress.entries@[j].matching.unwrap()) by {
            let m = post.leader.unwrap().progress.entries@[j].matching.unwrap();
            assert(post.leader.unwrap().progress.entries@[j].progress_spec() == self.leader.unwrap().progress.entries@[j].progress_spec());
            assert(self.leader.unwrap().progress.entries@[j].matching == Some(m));
            crate::ports::openraft::coupling::commit::lemma_lid_in_grow(self.state, post.state, m);
        }
        if post.leader.unwrap().progress.quorum_accepted is Some {
            crate::ports::openraft::coupling::commit::lemma_lid_in_grow(self.state, post.state, post.leader.unwrap().progress.quorum_accepted.unwrap());
        }
        let u = self.state.universe();
        let v = self.state.vote.data.leader_id;
        lemma_enc_order(u, v.term, v.node_id, v.term, v.node_id);
        let g = self.state.gs.log_g@;
        let g2 = post.state.gs.log_g@;
        let n = g.len() as int;
        assert(g2.len() == n + es.len());
        assert forall|p: int| #![trigger g2[p]] 0 <= p < g2.len() && post.state.log_ids.holds_index(p + 1) implies
            g2[p].term == enc(u, post.state.log_ids.leader_at(p + 1).term, post.state.log_ids.leader_at(p + 1).node_id)
            && u.contains(post.state.log_ids.leader_at(p + 1).node_id) && post.state.log_ids.leader_at(p + 1).term > 0 by {
            if p < n {
                assert(g2[p] == g[p]);
                assert(self.state.log_ids.holds_index(p + 1));
            } else {
                assert(g2[p] == es[p - n]);
            }
        }
        assert forall|p: int| #![trigger g2[p]] 0 <= p < g2.len() implies g2[p].change is NoChange && g2[p].term >= 1 by {
            if p < n { assert(g2[p] == g[p]); } else { assert(g2[p] == es[p - n]); }
        }
        // [O4-3] the batch is at the current term: the log's terms do not decrease; the committed id stays in the log
        assert(self.state.term_view() == replay(self.state.glog()).current_term);
        assert forall|i: int, j: int| #![trigger g2[i], g2[j]] 0 <= i < j < g2.len() implies g2[i].term <= g2[j].term by {
            if j < n { assert(g2[i] == g[i]); assert(g2[j] == g[j]); }
            else {
                assert(g2[j] == es[j - n]);
                if i < n { assert(g2[i] == g[i]); } else { assert(g2[i] == es[i - n]); }
            }
        }
        assert forall|i: int| #![trigger g2[i]] 0 <= i < g2.len() implies g2[i].term <= post.state.term_view() by {
            if i < n { assert(g2[i] == g[i]); } else { assert(g2[i] == es[i - n]); }
        }
        if let Some(c) = post.state.io_state.apply_progress.accepted {
            crate::ports::openraft::coupling::commit::lemma_lid_in_grow(self.state, post.state, c);
        }
        assert(post.alpha() == replay(post.state.glog()));
        Engine::lemma_wire_ok_frame(*self, post);
        // [O4-5] the held ids stay: the snapshot and the purge target too
        assert forall|j: int| #![trigger post.state.log_ids.at_view(j)] j <= self.state.commit_view()
            implies post.state.log_ids.at_view(j) == self.state.log_ids.at_view(j) by {
            reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
            if j >= 1 {
                lemma_at_view_holds(self.state.log_ids, j);
                lemma_at_view_holds(post.state.log_ids, j);
            }
        }
        lemma_snap_keep(self.state, post.state);
    }
}


/// [O4-4 (d)] A leader's append makes its accepted io the log io of its vote at the new last log id (`accept_log_io`
/// keeps the greater io; the old one names at most the old last id).
pub proof fn lemma_leader_io_append(st0: RaftState, st1: RaftState, w: crate::ports::openraft::type_config::alias::LeaderIdOf)
    requires
        st0.lead_io_ok(),
        st0.vote.data.leader_id == w, st0.vote.data.committed,
        st1.vote == st0.vote,
        st1.log_ids.last_spec() matches Some(nl) && nl.leader_id == w
            && (st0.log_ids.last_spec() matches Some(ol) ==> ol.index < nl.index
                && crate::ports::openraft::shims::verus_glue::is_le(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&ol.leader_id, &w))),
        st1.io_state.log_progress.accepted == (if <Option<crate::ports::openraft::raft_state::IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(
                &Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: w }, log_id: st1.log_ids.last_spec() })),
                &st0.io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater)
            { Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: w }, log_id: st1.log_ids.last_spec() })) }
            else { st0.io_state.log_progress.accepted }),
    ensures
        st1.lead_io_ok(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(w, true);
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    if let Some(crate::ports::openraft::raft_state::IOId::Vote(x)) = st0.io_state.log_progress.accepted {
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(x.leader_id, false, w, true);
    }
    if let Some(ol) = st0.log_ids.last_spec() {
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(st1.log_ids.last_spec().unwrap(), ol);
    }
}

} // verus!
