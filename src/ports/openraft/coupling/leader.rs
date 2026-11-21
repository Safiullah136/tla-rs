//! [O4-3] The leader path's recording: the leader appends a batch of entries, one `LClientRequest` per entry;
//! [O8-3d] the batch's membership entry (at most one, B row 17) records as `LProposeConfChange` (S9) at its position.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LClientRequest, config_after, outgoing_after, change_in_universe, change_legal, quorum_refines, committed_at_current_term_of, conf_entry_at};
use crate::protocol::RaftOR::membership::{LProposeConfChange, confs_applied};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::member::*;
use crate::ports::openraft::coupling::quorum::p_ge;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::{PayloadOf, LogIdOf, InstantOf};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::quorum_set::VecProgressEntry;
use crate::ports::openraft::engine::Engine;

verus! {


/// The spec value of an entry's payload (an uninterpreted view: the spec compares values, never reads them).
pub uninterp spec fn payload_value(p: PayloadOf) -> int;

/// [O8-3d] The spec entry of one payload at spec term `t` in universe `u`: a membership payload reads as the
/// configuration entry `LProposeConfChange` appends (value 0, the whole configuration as the change), any other as a
/// value with no change.
pub open spec fn payload_entry(t: int, u: Set<u64>, p: PayloadOf) -> LLogEntry {
    if p is Membership {
        LLogEntry { term: t, value: 0int, change: mem_change(u, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&p)) }
    } else {
        LLogEntry { term: t, value: payload_value(p), change: LConfChange::NoChange }
    }
}

/// The spec entries of a leader's batch at spec term `t`.
pub open spec fn batch_entries(t: int, u: Set<u64>, payloads: Seq<PayloadOf>) -> Seq<LLogEntry> {
    payloads.map_values(|p: PayloadOf| payload_entry(t, u, p))
}

/// [O8-3d] At most one configuration entry in the batch, at `jm` (B row 17); every other entry changes nothing.
pub open spec fn one_change(es: Seq<LLogEntry>, jm: Option<int>) -> bool {
    &&& jm matches Some(j) ==> 0 <= j < es.len() && !(es[j].change is NoChange)
    &&& forall|k: int| #![trigger es[k]] 0 <= k < es.len() && jm != Some(k) ==> es[k].change is NoChange
}

/// [O8-3d] The step of one entry on the state: a client request (`LClientRequest`), or, a configuration entry, the
/// proposal (`LProposeConfChange`, eager: the configuration switches at once, and the parent becomes the
/// known-committed entry, S9 §4f).
pub open spec fn cr_step(s: LState, e: LLogEntry) -> LState {
    if e.change is NoChange {
        LState { log: s.log.push(e), accepted: s.log.len() as int + 1, ..s }
    } else {
        LState { log: s.log.push(e), accepted: s.log.len() as int + 1,
            config: config_after(s.config, s.outgoing, e.change), outgoing: outgoing_after(s.config, s.outgoing, e.change),
            conf_index: s.log.len() as int + 1, conf_committed: s.conf_index, ..s }
    }
}

/// The writes of one entry on the state `s`: the log grown by the entry, the accepted prefix to it, and, a
/// configuration entry, the configuration, its index and the parent's.
pub open spec fn cr_sets(s: LState, e: LLogEntry) -> Seq<(LogField, LogValue)> {
    if e.change is NoChange {
        seq![
            (LogField::RaftLog, LogValue::VLog(s.log.push(e))),
            (LogField::Accepted, LogValue::VInt(s.log.len() as int + 1)),
        ]
    } else {
        seq![
            (LogField::RaftLog, LogValue::VLog(s.log.push(e))),
            (LogField::Accepted, LogValue::VInt(s.log.len() as int + 1)),
            (LogField::Config, LogValue::VIntSet(config_after(s.config, s.outgoing, e.change))),
            (LogField::Outgoing, LogValue::VIntSet(outgoing_after(s.config, s.outgoing, e.change))),
            (LogField::ConfIndex, LogValue::VInt(s.log.len() as int + 1)),
            (LogField::ConfCommitted, LogValue::VInt(s.conf_index)),
        ]
    }
}

/// The label of one entry's segment.
pub open spec fn cr_label(e: LLogEntry) -> ActionLabel {
    if e.change is NoChange { ActionLabel::ClientRequest { value: e.value } } else { ActionLabel::ProposeConfChange { change: e.change } }
}

/// The ghost log after the batch, one closed segment per entry.
pub open spec fn cr_log(l: Seq<Entry>, es: Seq<LLogEntry>) -> Seq<Entry>
    decreases es.len(),
{
    if es.len() == 0 { l } else {
        let lp = cr_log(l, es.drop_last());
        segment(lp, Entry::Tick, cr_sets(replay(lp), es.last()), Seq::<(int, LRaftMessage)>::empty(), cr_label(es.last()))
    }
}

/// [A20-7] The batch records no receipt: every segment is opened by a `Tick`.
pub proof fn lemma_cr_log_quiet(l: Seq<Entry>, es: Seq<LLogEntry>)
    ensures crate::ports::openraft::coupling::segment::quiet(l, cr_log(l, es)),
    decreases es.len(),
{
    use crate::ports::openraft::coupling::segment::{lemma_quiet_refl, lemma_quiet_trans, lemma_quiet_tick};
    if es.len() == 0 { lemma_quiet_refl(l); } else {
        lemma_cr_log_quiet(l, es.drop_last());
        let lp = cr_log(l, es.drop_last());
        lemma_quiet_tick(lp, cr_sets(replay(lp), es.last()), Seq::<(int, LRaftMessage)>::empty(), cr_label(es.last()));
        lemma_quiet_trans(l, lp, cr_log(l, es));
    }
}

/// The state after the batch.
pub open spec fn cr_post(s: LState, es: Seq<LLogEntry>) -> LState
    decreases es.len(),
{
    if es.len() == 0 { s } else { cr_step(cr_post(s, es.drop_last()), es.last()) }
}

/// [O8-3d] `cr_post` in closed form: the log grown by the batch, the accepted prefix to its end, and the configuration
/// fields as the one configuration entry (if any) sets them.
pub open spec fn cr_closed(s: LState, es: Seq<LLogEntry>, jm: Option<int>) -> LState {
    match jm {
        None => if es.len() == 0 { s } else { LState { log: s.log + es, accepted: s.log.len() as int + es.len() as int, ..s } },
        Some(j) => LState { log: s.log + es, accepted: s.log.len() as int + es.len() as int,
            config: config_after(s.config, s.outgoing, es[j].change), outgoing: outgoing_after(s.config, s.outgoing, es[j].change),
            conf_index: s.log.len() as int + j + 1, conf_committed: s.conf_index, ..s },
    }
}

pub proof fn lemma_cr_closed(s: LState, es: Seq<LLogEntry>, jm: Option<int>)
    requires one_change(es, jm),
    ensures cr_post(s, es) == cr_closed(s, es, jm),
    decreases es.len(),
{
    if es.len() == 0 {
    } else {
        let d = es.drop_last();
        let last = es.len() - 1;
        let jd: Option<int> = if jm == Some(last) { None } else { jm };
        assert(one_change(d, jd)) by {
            assert forall|k: int| #![trigger d[k]] 0 <= k < d.len() implies d[k] == es[k] by {}
        }
        lemma_cr_closed(s, d, jd);
        let sp = cr_closed(s, d, jd);
        let e = es.last();
        assert(s.log + es =~= (s.log + d).push(e));
        if d.len() == 0 { assert(s.log + d =~= s.log); }
        assert(sp.log == s.log + d);
        assert(sp.log.len() == s.log.len() + d.len());
        if let Some(j) = jm { if j < last { assert(d[j] == es[j]); } }
        assert(cr_step(sp, e).log == cr_closed(s, es, jm).log);
        assert(cr_step(sp, e) == cr_closed(s, es, jm));
    }
}

pub proof fn lemma_cr_sets(s: LState, e: LLogEntry)
    ensures apply_sets(s, cr_sets(s, e)) == cr_step(s, e),
{
    let q = cr_sets(s, e);
    if e.change is NoChange {
        assert(q.take(2) =~= q);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    } else {
        assert(q.take(6) =~= q);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    }
}

/// [O8-3d] The guards of the batch's configuration entry `e`, read at the batch's start `s` (S9 `LProposeConfChange`):
/// the entry's value is 0; the change names servers; it is legal against the active configuration (non-empty, quorums
/// meeting the active one's: `bridge_to`, B row 56); every configuration entry is applied (the effective one is the
/// last); the parent is committed or known committed (`ensure_committed`, §4f); the change refines the active
/// configuration's quorums or an entry of the current term is committed (F-O4's clause); and the commit index lies
/// in the log.
pub open spec fn change_guards(s: LState, c: LConstants, e: LLogEntry) -> bool {
    &&& e.value == 0int
    &&& change_in_universe(c, e.change)
    &&& change_legal(s.config, s.outgoing, e.change)
    &&& confs_applied(s)
    &&& s.conf_index <= s.commit_index || s.conf_committed == s.conf_index
    &&& quorum_refines(config_after(s.config, s.outgoing, e.change), outgoing_after(s.config, s.outgoing, e.change), s.config, s.outgoing) || committed_at_current_term_of(s)
    &&& 0 <= s.commit_index <= s.log.len()
}

/// [O8-3d] What the batch's recording needs of its entries at the pre-state `s`: the leader's term, at most one
/// configuration entry (at `jm`) with its guards, under the eager discipline.
pub open spec fn batch_ok(s: LState, c: LConstants, es: Seq<LLogEntry>, jm: Option<int>) -> bool {
    &&& s.role is Leader
    &&& forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == s.current_term
    &&& one_change(es, jm)
    &&& jm matches Some(j) ==> c.conf_eager && change_guards(s, c, es[j])
}

/// [O8-3d] The guards carry over the client requests before the configuration entry: they keep everything the guards
/// read but the log, which they grow by entries that change nothing.
pub proof fn lemma_guards_carry(s: LState, c: LConstants, d: Seq<LLogEntry>, e: LLogEntry)
    requires change_guards(s, c, e), forall|k: int| #![trigger d[k]] 0 <= k < d.len() ==> d[k].change is NoChange,
    ensures change_guards(cr_closed(s, d, None), c, e),
{
    let sp = cr_closed(s, d, None);
    if d.len() > 0 {
        assert forall|i: int| sp.conf_index < i <= sp.log.len() && i <= sp.log.len() implies !#[trigger] conf_entry_at(sp, i) by {
            if i <= s.log.len() { assert(sp.log[i - 1] == s.log[i - 1]); assert(!conf_entry_at(s, i)); } else { assert(sp.log[i - 1] == d[i - 1 - s.log.len()]); }
        }
        if committed_at_current_term_of(s) { assert(sp.log[s.commit_index - 1] == s.log[s.commit_index - 1]); }
    }
}

/// The batch keeps the log layer's invariant and replays to the grown state.
pub proof fn lemma_batch(l: Seq<Entry>, es: Seq<LLogEntry>, c: LConstants, jm: Option<int>)
    requires
        crate::protocol::RaftOR::ghost_log::log_inv(l, c),
        crate::protocol::RaftOR::ghost_log::wf(l),
        crate::protocol::RaftOR::ghost_log::routed(l),
        fully_closed(l),
        batch_ok(replay(l), c, es, jm),
    ensures
        crate::protocol::RaftOR::ghost_log::log_inv(cr_log(l, es), c),
        crate::protocol::RaftOR::ghost_log::wf(cr_log(l, es)),
        crate::protocol::RaftOR::ghost_log::routed(cr_log(l, es)),
        fully_closed(cr_log(l, es)),
        replay(cr_log(l, es)) == cr_post(replay(l), es),
        l.is_prefix_of(cr_log(l, es)),
        (crate::protocol::ghost_log_tickets_bridge::seq_disc::<crate::protocol::RaftOR::ghost_log::RaftOrP>(l) && crate::protocol::ghost_log_tickets_bridge::canonical::<crate::protocol::RaftOR::ghost_log::RaftOrP>(l)) ==>
            (crate::protocol::ghost_log_tickets_bridge::seq_disc::<crate::protocol::RaftOR::ghost_log::RaftOrP>(cr_log(l, es)) && crate::protocol::ghost_log_tickets_bridge::canonical::<crate::protocol::RaftOR::ghost_log::RaftOrP>(cr_log(l, es))),   // [O10-13]
    decreases es.len(),
{
    let s0 = replay(l);
    if es.len() == 0 {
        lemma_prefix_refl(l);
    } else {
        let d = es.drop_last();
        let last = es.len() - 1;
        let jd: Option<int> = if jm == Some(last) { None } else { jm };
        assert forall|k: int| #![trigger d[k]] 0 <= k < d.len() implies d[k] == es[k] by {}
        assert(batch_ok(s0, c, d, jd));
        lemma_batch(l, d, c, jd);
        let lp = cr_log(l, d);
        let sp = replay(lp);
        lemma_cr_closed(s0, d, jd);
        assert(sp == cr_closed(s0, d, jd));
        let e = es.last();
        let sets = cr_sets(sp, e);
        let label = cr_label(e);
        let no_sends = Seq::<(int, LRaftMessage)>::empty();
        lemma_cr_sets(sp, e);
        lemma_apply_sets_empty(sp);
        assert(sp.role is Leader);
        assert(sp.current_term == s0.current_term);
        if e.change is NoChange {
            assert(e == (LLogEntry { term: sp.current_term, value: e.value, change: LConfChange::NoChange }));
            assert(LClientRequest(sp, apply_sets(sp, sets), c, e.value, send_msgs(no_sends)));
        } else {
            assert(jm == Some(last));
            lemma_guards_carry(s0, c, d, e);
            assert(change_guards(sp, c, e));
            assert(e == (LLogEntry { term: sp.current_term, value: 0int, change: e.change }));
            assert(LProposeConfChange(sp, apply_sets(sp, sets), c, e.change, send_msgs(no_sends)));
        }
        assert(segment_ok(sp, c, Entry::Tick, sets, no_sends, label));
        lemma_segment(lp, Entry::Tick, sets, no_sends, label, c);
        lemma_prefix_trans(l, lp, cr_log(l, es));
    }
}

impl RaftState {
    /// [O4-3] The leader's batch: one `LClientRequest` per entry ([O8-3d] `LProposeConfChange` for the configuration
    /// entry at `jm`, if any), and the shadow log grown by the entries.
    pub fn record_batch(&mut self, Ghost(es): Ghost<Seq<LLogEntry>>, Ghost(jm): Ghost<Option<int>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            batch_ok(replay(old(self).glog()), old(self).gc(), es, jm),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self), // [O11] the log only grows
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == cr_post(replay(old(self).glog()), es),
            replay(self.glog()) == cr_closed(replay(old(self).glog()), es, jm),   // [O8-3d] the closed form (the callers read the role and the commit)
            old(self).glog().is_prefix_of(self.glog()),
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),   // [O10-13]
            *self == (RaftState { gs: GhostState {
                tl: self.gs.tl,
                log_g: Ghost(old(self).gs.log_g@ + es),
                accepted_g: Ghost(if es.len() == 0 { old(self).gs.accepted_g@ } else { (old(self).gs.log_g@.len() + es.len()) as int }),
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.glog();
        proof { lemma_batch(l, es, self.gc(), jm); lemma_cr_closed(replay(l), es, jm); lemma_cr_log_quiet(l, es); }   // [A20-7] no receipt
        self.ghost_extend(Ghost(cr_log(l, es)), Ghost(None));   // [O10-13] the batch sends nothing
        proof { reveal(RaftState::tick_post); }
        self.gs.log_g = Ghost(self.gs.log_g@ + es);
        self.gs.accepted_g = Ghost(if es.len() == 0 { self.gs.accepted_g@ } else { self.gs.log_g@.len() as int });
    }
}

impl Engine {
    /// [O8-3d] The batch's spec entries satisfy the batch's guards: `batch_mem` names its one membership payload (B row
    /// 17); the proposal's guards as `leader_append_entries` states them (`conf_guards`: K1, `bridge_to`, F-O4's
    /// clause), at a parent known committed (`ensure_committed`: the effective entry is the committed one), are S9's.
    pub(crate) proof fn lemma_batch_ok(&self, ps: Seq<PayloadOf>, m: MembershipOf)
        requires
            self.inv(), self.leader is Some,
            forall|k1: int, k2: int| #![trigger ps[k1], ps[k2]] 0 <= k1 < k2 < ps.len() && ps[k1] is Membership ==> !(ps[k2] is Membership),
            batch_mem(ps) matches Some(j) ==> mem_same(m, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[j]))
                && conf_guards(self.state, m) && self.state.eff_index() == self.state.com_index(),
        ensures
            batch_ok(replay(self.state.glog()), self.state.gc(), batch_entries(replay(self.state.glog()).current_term, self.state.universe(), ps), batch_mem(ps)),
            batch_mem(ps) matches Some(j) ==> batch_entries(replay(self.state.glog()).current_term, self.state.universe(), ps)[j].change == mem_change(self.state.universe(), m),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf);
        let s = replay(self.state.glog());
        let c = self.state.gc();
        let u = self.state.universe();
        let es = batch_entries(s.current_term, u, ps);
        let jm = batch_mem(ps);
        assert(s == self.alpha());
        assert(s.role is Leader);
        assert forall|k: int| #![trigger es[k]] 0 <= k < es.len() implies es[k].term == s.current_term && (jm != Some(k) ==> es[k].change is NoChange) by {
            assert(es[k] == payload_entry(s.current_term, u, ps[k]));
            if ps[k] is Membership {
                assert(jm is Some);
                let j = jm.unwrap();
                assert(ps[j] is Membership);
                if j < k { assert(!(ps[k] is Membership)); } else if k < j { assert(!(ps[j] is Membership)); }
            }
        }
        if let Some(j) = jm {
            assert(0 <= j < ps.len() && ps[j] is Membership);
            let mp = <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&ps[j]);
            lemma_mem_same(u, m, mp);
            assert(es[j] == payload_entry(s.current_term, u, ps[j]));
            assert(es[j].change == mem_change(u, mp));
            let e = es[j];
            let nv = mem_view(u, m);
            // the change names servers (K1)
            lemma_mem_view_in_servers(u, m, c.servers);
            // legal: a non-empty incoming configuration whose quorums meet the active one's (B row 56)
            if m.configs.len() >= 2 { assert(m.configs[1]@.subset_of(u) && m.configs[1]@.len() >= 1); lemma_idx_view_len(u, m.configs[1]@); }
            else { assert(m.configs[0]@.subset_of(u) && m.configs[0]@.len() >= 1); lemma_idx_view_len(u, m.configs[0]@); }
            assert(nv.0.len() >= 1);
            assert(!(nv.0 =~= Set::<int>::empty())) by { if nv.0 =~= Set::<int>::empty() { assert(nv.0 == Set::<int>::empty()); assert(nv.0.len() == 0); } }
            assert(s.config == self.state.active_conf().0 && s.outgoing == self.state.active_conf().1);
            // every configuration entry is applied: the entries past the effective one change nothing (`mem_ok`)
            assert(s.conf_index == self.state.eff_index());
            assert forall|i: int| s.conf_index < i <= s.log.len() && i <= s.log.len() implies !#[trigger] conf_entry_at(s, i) by {
                assert(self.state.gs.log_g@[i - 1].change is NoChange);
            }
            // the parent is known committed (`ensure_committed`)
            assert(s.conf_committed == self.state.com_index());
            // the commit index lies in the log
            if let Some(x) = self.state.io_state.apply_progress.accepted { assert(self.state.lid_in(x)); }
            assert(0 <= s.commit_index <= s.log.len());
            assert(change_guards(s, c, e));
        }
    }
}

impl Engine {
    /// [O4-3] A leader's batch of `k` entries keeps the invariant: the log ids grew by the batch at the leader's
    /// id (`leader_append_entries`), the shadow log by the batch's spec entries (`record_client_requests`), and no
    /// message was output.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]   // at the default limit's edge in the merged crate (F-O2's wider `wf`); [O12] 30 before `log_ok` gained `ahead_ok`
    pub(crate) proof fn lemma_append_coupled(&self, post: Engine, es: Seq<LLogEntry>, jm: Option<int>)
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
            // the recording ([O8-3d] `batch_ok`: the leader's term, at most one configuration entry at `jm`, its guards)
            es.len() >= 1,
            batch_ok(replay(self.state.glog()), self.state.gc(), es, jm),
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            replay(post.state.glog()) == (LState { sent_len: replay(post.state.glog()).sent_len, ..cr_post(replay(self.state.glog()), es) }),
            self.state.glog().is_prefix_of(post.state.glog()),
            post.state.gs == (GhostState { tl: post.state.gs.tl, log_g: Ghost(self.state.gs.log_g@ + es),
                accepted_g: Ghost(if es.len() == 0 { self.state.gs.accepted_g@ } else { (self.state.gs.log_g@.len() + es.len()) as int }),
                ..self.state.gs }),
            // the eager sends after the batch (§2.7)
            crate::ports::openraft::coupling::sends::sends_ok(post.state.glog(), post.state.gc()),
            out_frame(self.output, post.output),
            RaftState::raw_grows(&self.state, &post.state), RaftState::bounds_kept(&self.state, &post.state),   // [O10-13] the reply binding's transport
            post.leader.unwrap().noop_log_id == self.leader.unwrap().noop_log_id,   // [O4-7]
            // [O8-3d] no configuration entry: the membership, the progress (its values) and the clock are kept; one: it
            // was appended (`append_membership`) and the progress rebuilt on it (a kept entry keeps its matching, a
            // new voter matches nothing, a new clock is at the bottom, the accepted value is a voter's or the bottom)
            jm is None ==> post.state.membership_state == self.state.membership_state
                && post.leader.unwrap().progress.same_values(self.leader.unwrap().progress)
                && post.leader.unwrap().clock_progress == self.leader.unwrap().clock_progress,
            jm matches Some(j) ==> ({
                let m = eff_mem(post.state);
                let l1 = *self.leader.unwrap();
                let l2 = *post.leader.unwrap();
                &&& es[j].change == mem_change(self.state.universe(), m)
                &&& mem_wf(self.state.universe(), m)
                &&& post.state.membership_state.committed == self.state.membership_state.effective
                &&& (*post.state.membership_state.effective).log_id is Some
                &&& post.state.eff_index() == self.state.gs.log_g@.len() + j + 1
                &&& (*post.state.membership_state.effective).log_id.unwrap().leader_id == self.state.vote.data.leader_id   // [contract audit] the leader's own id
                &&& mem_same(*l2.progress.quorum_set, m)
                &&& mem_same(*l2.clock_progress.quorum_set, *l2.progress.quorum_set)
                &&& (forall|p: Option<LogIdOf>| #[trigger] p_ge(p, l2.progress.quorum_accepted)) || l2.progress.qa_of_voter()
                &&& forall|t: int| #![trigger l2.progress.entries@[t]] 0 <= t < l2.progress.entries@.len() ==> kept_matching(l1.progress.entries@, l2.progress.entries@[t]) || l2.progress.entries@[t].matching is None
                &&& forall|t: int| #![trigger l2.clock_progress.entries@[t]] 0 <= t < l2.clock_progress.entries@.len() ==> l1.clock_progress.entries@.contains(l2.clock_progress.entries@[t]) || (forall|p: Option<InstantOf>| #[trigger] p_ge(p, l2.clock_progress.entries@[t].val))
            }),
        ensures
            post.inv(),
    {
        hide(crate::protocol::RaftOR::raft::LRestart); // [B45, M1b/M1c] the widened restart is not read here and tipped this over its limit
        let u = self.state.universe();
        let s0 = replay(self.state.glog());
        let l1 = *self.leader.unwrap();
        let l2 = *post.leader.unwrap();
        lemma_cr_closed(s0, es, jm);   // [O8-3d] the replayed state in closed form
        assert forall|p: int| #![trigger post.state.gs.log_g@[p]] 0 <= p < self.state.gs.log_g@.len() implies post.state.gs.log_g@[p] == self.state.gs.log_g@[p] by {}
        if let Some(j) = jm {
            RaftState::lemma_mem_append(self.state, post.state, es, j);   // [O8-3d] the configuration entry appended
        } else {
            assert forall|p: int| #![trigger post.state.gs.log_g@[p]] self.state.gs.log_g@.len() <= p < post.state.gs.log_g@.len() implies post.state.gs.log_g@[p].change is NoChange by {
                assert(post.state.gs.log_g@[p] == es[p - self.state.gs.log_g@.len()]);
            }
            RaftState::lemma_mem_keep(self.state, post.state);   // [O8-3d]
        }
        let ghost nn = self.leader.unwrap().noop_log_id.index as int;   // [O4-7] the blank entry is in the grown log
        if nn <= self.state.gs.log_g@.len() {
            assert((self.state.gs.log_g@ + es)[nn - 1] == self.state.gs.log_g@[nn - 1]);
        } else {
            assert((self.state.gs.log_g@ + es)[nn - 1] == es[0]);
        }
        assert(l2.progress.voter_count <= l2.progress.entries.len()) by { reveal(Engine::wf); reveal(Engine::leader_wf); }
        // [O4-3] V2: every entry's matching is one this leader's progress held (the same entry, or [O8-3d] a kept one),
        // a log id of the grown log; the spec knows as much as before
        assert forall|t: int| #![trigger l2.progress.entries@[t]]
            0 <= t < l2.progress.entries@.len() && l2.progress.entries@[t].matching is Some
            implies ({
                let e = l2.progress.entries@[t];
                let m = e.matching.unwrap();
                &&& post.state.lid_in(m)
                &&& e.id == self.config.id ==> m.index as int <= post.state.gs.durable_g@
                &&& (e.id != self.config.id && u.contains(e.id)) ==> replay(post.state.glog()).match_index.contains_key(rank(u, e.id) as u64) && m.index <= replay(post.state.glog()).match_index[rank(u, e.id) as u64]
                &&& e.id != self.config.id ==> crate::ports::openraft::coupling::stream::held_prev(post.state, Some(m), post.state.gview())   // [O10-15] the shadow log only grew
            }) by {
            let e = l2.progress.entries@[t];
            let m = e.matching.unwrap();
            let i: int = if jm is None { t } else { choose|i: int| 0 <= i < l1.progress.entries@.len() && (#[trigger] l1.progress.entries@[i]).id == e.id && l1.progress.entries@[i].matching == e.matching };
            if jm is None {
                assert(l2.progress.entries@[t].progress_spec() == l1.progress.entries@[t].progress_spec());
                assert(l2.progress.entries@[t].id_spec() == l1.progress.entries@[t].id_spec());
            } else {
                assert(kept_matching(l1.progress.entries@, e));
            }
            assert(0 <= i < l1.progress.entries@.len() && l1.progress.entries@[i].matching == Some(m) && l1.progress.entries@[i].id == e.id);
            crate::ports::openraft::coupling::commit::lemma_lid_in_grow(self.state, post.state, m);
            if e.id != self.config.id && m.index >= 1 {   // [O10-15] the held position lies in the old shadow log
                assert(crate::ports::openraft::coupling::stream::held_prev(self.state, Some(m), self.state.gview()));
                assert(post.state.gs.log_g@[m.index - 1] == self.state.gs.log_g@[m.index - 1]);
            }
        }
        if l2.progress.quorum_accepted is Some {
            let qa = l2.progress.quorum_accepted.unwrap();
            if jm is None {
                crate::ports::openraft::coupling::commit::lemma_lid_in_grow(self.state, post.state, qa);
            } else {   // [O8-3d] the rebuilt accepted value is a voter's matching (the bottom is `None`)
                crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id();
                assert(!p_ge(None::<LogIdOf>, Some(qa)));
                let t = choose|t: int| 0 <= t < l2.progress.voter_count && t < l2.progress.entries.len() && #[trigger] l2.progress.entries@[t].progress_spec() == l2.progress.quorum_accepted;
                assert(l2.progress.entries@[t].matching == Some(qa));
            }
        }
        if jm is Some {   // [O4-7] the read clock ([O8-3d] rebuilt: a kept entry, or one at the bottom)
            crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant();
            let rs = replay(post.state.glog()).pending_reads;
            let ks = post.state.gs.rkeys_g@;
            let cp = l2.clock_progress;
            assert forall|p: int, t: int| #![trigger rs[p], cp.entries@[t]]
                0 <= p < rs.len() && 0 <= t < cp.entries@.len() && cp.entries@[t].val is Some && ilt(ks[rs[p].ctx], cp.entries@[t].val.unwrap())
                implies rs[p].acks.contains(rank(u, cp.entries@[t].id)) by {
                let e = cp.entries@[t];
                if l1.clock_progress.entries@.contains(e) {
                    let i0 = choose|i0: int| 0 <= i0 < l1.clock_progress.entries@.len() && l1.clock_progress.entries@[i0] == e;
                    assert(rs[p].acks.contains(rank(u, l1.clock_progress.entries@[i0].id)));
                } else {
                    assert(p_ge(None::<InstantOf>, e.val));
                    assert(false);
                }
            }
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
        assert forall|p: int| #![trigger g2[p]] 0 <= p < g2.len() implies g2[p].term >= 1 by {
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
        // [O8-3d] the view after the batch: the configuration fields as the closed form sets them
        assert(post.alpha().config == replay(post.state.glog()).config && post.alpha().outgoing == replay(post.state.glog()).outgoing);
        assert(post.alpha().conf_index == replay(post.state.glog()).conf_index && post.alpha().conf_committed == replay(post.state.glog()).conf_committed);
        assert(post.alpha() == replay(post.state.glog()));
        Engine::lemma_wire_ok_frame(*self, post);
        Engine::lemma_resp_ok_kept(*self, post);   // [O10-13]
        // [O4-5] the held ids stay: the snapshot and the purge target too
        assert(post.state.log_ids.wf() && self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        assert forall|j: int| #![trigger post.state.log_ids.at_view(j)] j <= self.state.commit_view()
            implies post.state.log_ids.at_view(j) == self.state.log_ids.at_view(j) by {
            reveal(crate::ports::openraft::engine::LogIdList::wf);
            if j >= 1 {
                lemma_at_view_holds(self.state.log_ids, j);
                lemma_at_view_holds(post.state.log_ids, j);
            }
        }
        lemma_snap_keep(self.state, post.state);
        // [contract audit] the memberships' log ids stay this log's
        lemma_append_mem_ids(self.state, post.state, self.state.vote.data.leader_id, jm is Some);
        // [contract audit, B row 14] the invariant in three separate queries (one query over all of it runs out of
        // resources once `Leader::wf` grew a clause)
        assert(post.universe_ok() && post.state.log_ok() && fully_closed(post.state.glog()) && post.coupled() && post.state.log_ids_agree(post.state.gview()) && post.state.gate_log(post.state.gview()) && post.state.mem_ok(post.state.gview()) && post.state.mem_ids_in()) by {}
        assert(post.state.grant_ok(post.state.gview()) && post.wire_ok() && post.roles_ok() && post.tally_ok(post.state.gview()) && post.qs_inv() && post.leader_ok(post.state.gview()) && post.state.log_mono(post.state.gview()) && post.state.commit_in()) by {}
        assert(post.state.snap_in() && post.state.ctx_ok(post.state.gview()) && post.noop_e(post.state.gview()) && post.clock_ok(post.state.gview()) && post.acc_ok_e(post.state.gview()) && post.cc_e() && post.lead_cc_e() && post.resp_ok() && post.cc_vote_e(None) && post.noop_in(post.state.gview())) by {}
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
