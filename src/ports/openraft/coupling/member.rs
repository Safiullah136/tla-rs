//! [O8-3] Membership as the spec reads it (coupling.md §2.13): a membership entry is a `SetConfig` (S9), and the
//! node's active configuration is its effective membership (`MembershipState.effective`, the last membership entry
//! of its log), or the initial configuration while that is the initialization entry at index 0 or there is none.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::log_id_index;
use crate::ports::openraft::entry::EntryPayload;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::raft_state::RaftState;

verus! {

pub type MembershipOf = crate::ports::openraft::Membership<u64, crate::ports::openraft::EmptyNode>;

/// A membership as the spec's configuration pair: `[A]` ↦ `(A, ∅)`, `[old, new]` ↦ `(new, old)` (openraft's joint
/// configuration is `[last, goal]`, `Membership::next_coherent`), the nodes read as their ranks.
pub open spec fn mem_view(u: Set<u64>, m: MembershipOf) -> (Set<int>, Set<int>) {
    if m.configs.len() >= 2 {
        (idx_view(u, m.configs[1]@), idx_view(u, m.configs[0]@))
    } else if m.configs.len() == 1 {
        (idx_view(u, m.configs[0]@), Set::<int>::empty())
    } else {
        (Set::<int>::empty(), Set::<int>::empty())
    }
}

/// A membership entry's change: the whole configuration.
pub open spec fn mem_change(u: Set<u64>, m: MembershipOf) -> LConfChange {
    LConfChange::SetConfig { incoming: mem_view(u, m).0, outgoing: mem_view(u, m).1 }
}

/// A payload's change: a membership payload sets the configuration, any other changes nothing.
pub open spec fn pay_change(u: Set<u64>, p: PayloadOf) -> LConfChange {
    match p {
        EntryPayload::Membership(m) => mem_change(u, m),
        _ => LConfChange::NoChange,
    }
}

/// [K row] A membership the protocol builds: one or two configurations (a uniform or a joint one), of nodes of the
/// universe (K1).
pub open spec fn mem_wf(u: Set<u64>, m: MembershipOf) -> bool {
    &&& 1 <= m.configs.len() <= 2
    &&& forall|i: int| #![trigger m.configs[i]] 0 <= i < m.configs.len() ==> m.configs[i]@.subset_of(u)
}

/// The effective membership, in specifications.
pub open spec fn eff_mem(st: RaftState) -> MembershipOf {
    (*st.membership_state.effective).membership
}

/// An entry's membership, in specifications.
pub open spec fn entry_mem(e: EntryOf) -> MembershipOf {
    <EntryOf as crate::ports::openraft::entry::RaftEntry>::membership_spec(&e)
}

/// [O8-3c] The default membership (`StoredMembership::default`): no configuration, no node.
pub open spec fn mem_empty(m: MembershipOf) -> bool {
    m.configs.len() == 0 && m.nodes@ =~= Map::<u64, crate::ports::openraft::EmptyNode>::empty()
}

/// A quorum set's membership, in specifications.
pub open spec fn qs_mem(qs: crate::ports::openraft::proposer::LeaderQuorumSet) -> MembershipOf { *qs }

/// [O8-3c] A leader's or a candidate's quorum set is (a copy of) the effective membership, an entry's.
pub open spec fn qs_ok(qs: crate::ports::openraft::proposer::LeaderQuorumSet, st: RaftState) -> bool {
    &&& (*st.membership_state.effective).log_id is Some
    &&& mem_same(*qs, eff_mem(st))
}

/// Ranks of two subsets of the universe meet where the subsets do.
pub proof fn lemma_idx_view_inter(u: Set<u64>, a: Set<u64>, c: Set<u64>)
    requires u.finite(), a.subset_of(u), c.subset_of(u),
    ensures idx_view(u, a).intersect(idx_view(u, c)) == idx_view(u, a.intersect(c)),
{
    assert forall|r: int| #[trigger] idx_view(u, a).intersect(idx_view(u, c)).contains(r) implies idx_view(u, a.intersect(c)).contains(r) by {
        let x = choose|x: u64| #[trigger] a.contains(x) && rank(u, x) == r;
        let y = choose|y: u64| #[trigger] c.contains(y) && rank(u, y) == r;
        if x < y { lemma_rank_lt(u, x, y); }
        if y < x { lemma_rank_lt(u, y, x); }
        assert(a.intersect(c).contains(x));
    }
    assert forall|r: int| #[trigger] idx_view(u, a.intersect(c)).contains(r) implies idx_view(u, a).intersect(idx_view(u, c)).contains(r) by {
        let x = choose|x: u64| #[trigger] a.intersect(c).contains(x) && rank(u, x) == r;
        assert(a.contains(x) && c.contains(x));
    }
    assert(idx_view(u, a).intersect(idx_view(u, c)) =~= idx_view(u, a.intersect(c)));
}

/// A majority of one configuration, in ranks.
pub proof fn lemma_cfg_majority(u: Set<u64>, c: Set<u64>, a: Set<u64>)
    requires u.finite(), c.subset_of(u), a.subset_of(u), 2 * a.intersect(c).len() > c.len(),
    ensures crate::protocol::RaftOR::raft::majority_of(idx_view(u, a), idx_view(u, c)),
{
    lemma_idx_view_inter(u, a, c);
    lemma_idx_view_len(u, a.intersect(c));
    lemma_idx_view_len(u, c);
}

/// [O8-3c] A quorum of a membership (a majority of each of its configurations) is a quorum of its view.
pub proof fn lemma_mem_quorum(u: Set<u64>, m: MembershipOf, a: Set<u64>)
    requires u.finite(), mem_wf(u, m), crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a), a.subset_of(u),
    ensures crate::protocol::RaftOR::raft::quorum_ok(idx_view(u, a), mem_view(u, m).0, mem_view(u, m).1),
{
    assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[0], a));
    if m.configs.len() == 1 {
        lemma_cfg_majority(u, m.configs[0]@, a);
    } else {
        assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[1], a));
        lemma_cfg_majority(u, m.configs[0]@, a);
        lemma_cfg_majority(u, m.configs[1]@, a);
    }
}

/// A quorum restricted to the configuration's voters is still one.
pub proof fn lemma_quorum_restrict(q: Set<int>, cfg: Set<int>, out: Set<int>)
    requires crate::protocol::RaftOR::raft::quorum_ok(q, cfg, out),
    ensures crate::protocol::RaftOR::raft::quorum_ok(q.intersect(cfg.union(out)), cfg, out),
{
    assert(q.intersect(cfg.union(out)).intersect(cfg) =~= q.intersect(cfg));
    assert(q.intersect(cfg.union(out)).intersect(out) =~= q.intersect(out));
}

/// [O8-3c] A quorum of a membership, its part in the universe in ranks, is a quorum of its view; no quorum is empty.
pub proof fn lemma_mem_quorum_any(u: Set<u64>, m: MembershipOf, a: Set<u64>)
    requires u.finite(), mem_wf(u, m), crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a),
    ensures
        crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a.intersect(u)),
        crate::protocol::RaftOR::raft::quorum_ok(idx_view(u, a.intersect(u)), mem_view(u, m).0, mem_view(u, m).1),
        a != Set::<u64>::empty(),
{
    assert forall|i: int| #![trigger m.configs[i]] 0 <= i < m.configs.len() implies crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[i], a.intersect(u)) by {
        assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[i], a));
        assert(a.intersect(u).intersect(m.configs[i]@) =~= a.intersect(m.configs[i]@));
    }
    lemma_mem_quorum(u, m, a.intersect(u));
    assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[0], a));
    if a == Set::<u64>::empty() { assert(a.intersect(m.configs[0]@) =~= Set::<u64>::empty()); }
}

/// A superset of a quorum is a quorum.
pub proof fn lemma_quorum_mono(q: Set<int>, q2: Set<int>, cfg: Set<int>, out: Set<int>)
    requires q.subset_of(q2), cfg.finite(), out.finite(), crate::protocol::RaftOR::raft::quorum_ok(q, cfg, out),
    ensures crate::protocol::RaftOR::raft::quorum_ok(q2, cfg, out),
{
    vstd::set_lib::lemma_len_subset(q.intersect(cfg), q2.intersect(cfg));
    vstd::set_lib::lemma_len_subset(q.intersect(out), q2.intersect(out));
}

/// A membership's view is finite.
pub proof fn lemma_mem_view_finite(u: Set<u64>, m: MembershipOf)
    requires u.finite(), mem_wf(u, m),
    ensures mem_view(u, m).0.finite(), mem_view(u, m).1.finite(),
{
    vstd::set_lib::lemma_len_subset(m.configs[0]@, u);
    if m.configs.len() >= 2 { vstd::set_lib::lemma_len_subset(m.configs[1]@, u); }
}

/// [O8-3] Two memberships with the same configurations (a clone; the nodes' data is not read).
pub open spec fn mem_same<NID: crate::ports::openraft::node::NodeId, N: crate::ports::openraft::node::Node>(a: crate::ports::openraft::Membership<NID, N>, b: crate::ports::openraft::Membership<NID, N>) -> bool {
    &&& a.configs.len() == b.configs.len()
    &&& forall|i: int| #![trigger a.configs[i]] 0 <= i < a.configs.len() ==> a.configs[i]@ == b.configs[i]@
    &&& a.nodes@ == b.nodes@
}

/// The same configurations read the same.
pub proof fn lemma_mem_same(u: Set<u64>, a: MembershipOf, b: MembershipOf)
    requires mem_same(a, b),
    ensures mem_view(u, a) == mem_view(u, b), mem_wf(u, a) == mem_wf(u, b), mem_change(u, a) == mem_change(u, b),
{
    if a.configs.len() >= 1 { assert(a.configs[0]@ == b.configs[0]@); }
    if a.configs.len() >= 2 { assert(a.configs[1]@ == b.configs[1]@); }
    assert(mem_wf(u, a) ==> mem_wf(u, b)) by {
        if mem_wf(u, a) { assert forall|i: int| #![trigger b.configs[i]] 0 <= i < b.configs.len() implies b.configs[i]@.subset_of(u) by { assert(a.configs[i]@ == b.configs[i]@); } }
    }
    assert(mem_wf(u, b) ==> mem_wf(u, a)) by {
        if mem_wf(u, b) { assert forall|i: int| #![trigger a.configs[i]] 0 <= i < a.configs.len() implies a.configs[i]@.subset_of(u) by { assert(a.configs[i]@ == b.configs[i]@); } }
    }
}

pub type EntryOf = <crate::ports::openraft::type_config_impl::C as crate::ports::openraft::RaftTypeConfig>::Entry;
pub type StoredOf = crate::ports::openraft::type_config::alias::StoredMembershipOf;

/// The positions (ascending) of the last two membership entries of `es` from `i` on (`last_two_memberships`).
pub open spec fn back_mems(es: Seq<EntryOf>, i: int) -> Seq<int>
    decreases es.len() - i,
{
    if i < 0 || i >= es.len() {
        Seq::<int>::empty()
    } else {
        let r = back_mems(es, i + 1);
        if <EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[i]) && r.len() < 2 { seq![i].add(r) } else { r }
    }
}

/// Once two are found, an earlier start finds the same two.
pub proof fn lemma_back_mems_full(es: Seq<EntryOf>, j: int, i: int)
    requires 0 <= j <= i <= es.len(), back_mems(es, i).len() == 2,
    ensures back_mems(es, j) == back_mems(es, i),
    decreases i - j,
{
    if j < i { lemma_back_mems_full(es, j + 1, i); }
}

/// The positions lie in `[i, len)`, ascending, at membership entries; at most two.
pub proof fn lemma_back_mems_facts(es: Seq<EntryOf>, i: int)
    requires 0 <= i <= es.len(),
    ensures
        back_mems(es, i).len() <= 2,
        forall|k: int| #![trigger back_mems(es, i)[k]] 0 <= k < back_mems(es, i).len() ==> i <= back_mems(es, i)[k] < es.len()
            && <EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[back_mems(es, i)[k]]),
        back_mems(es, i).len() == 2 ==> back_mems(es, i)[0] < back_mems(es, i)[1],
        (forall|k: int| #![trigger es[k]] i <= k < es.len() ==> !<EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[k])) ==> back_mems(es, i).len() == 0,
    decreases es.len() - i,
{
    if i < es.len() { lemma_back_mems_facts(es, i + 1); }
}

/// A stored membership is the one of the `k`-th entry: its log id, and its configurations.
pub open spec fn stored_at(sm: StoredOf, es: Seq<EntryOf>, k: int) -> bool {
    &&& sm.log_id == Some(es[k].log_id)
    &&& mem_same(sm.membership, <EntryOf as crate::ports::openraft::entry::RaftEntry>::membership_spec(&es[k]))
}

pub open spec fn eff_of(m: crate::ports::openraft::type_config::alias::MembershipStateOf) -> StoredOf { *m.effective }

pub open spec fn com_of(m: crate::ports::openraft::type_config::alias::MembershipStateOf) -> StoredOf { *m.committed }

/// Two stored memberships alike: the same log id, the same configurations.
pub open spec fn stored_same(a: StoredOf, b: StoredOf) -> bool {
    a.log_id == b.log_id && mem_same(a.membership, b.membership)
}

/// [O8-3] A snapshot install: a revert at most, then each of the effective and the committed membership kept or
/// replaced by (a copy of) the snapshot's.
pub open spec fn mem_snap(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf, sm: StoredOf) -> bool {
    &&& (b.effective == a.effective || b.effective == a.committed || stored_same(*b.effective, sm))
    &&& (b.committed == a.committed || stored_same(*b.committed, sm))
    &&& (*b.effective).log_id is None ==> b.committed == b.effective
}

/// [O8-3] A function that installs no membership: the effective membership stays, and the committed one stays or
/// becomes the effective one (`MembershipState::commit`). Closed under composition.
pub open spec fn mem_frame(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf) -> bool {
    &&& b.effective == a.effective
    &&& (b.committed == a.committed || b.committed == a.effective)
}

/// [O8-3] A function that may revert the effective membership to the committed one (a truncation) and installs no
/// other.
pub open spec fn mem_revert(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf) -> bool {
    &&& b.committed == a.committed
    &&& (b.effective == a.effective || b.effective == a.committed)
}

impl RaftState {
    /// The index of the effective membership's entry (0: the initialization entry, or none yet).
    pub open spec fn eff_index(&self) -> int {
        log_id_index((*self.membership_state.effective).log_id)
    }

    pub open spec fn com_index(&self) -> int {
        log_id_index((*self.membership_state.committed).log_id)
    }

    /// The active configuration (α's `config`, `outgoing`): the effective membership's above index 0, else the
    /// initial one.
    pub open spec fn active_conf(&self) -> (Set<int>, Set<int>) {
        if self.eff_index() >= 1 {
            mem_view(self.universe(), (*self.membership_state.effective).membership)
        } else {
            (self.gc().init_config, Set::<int>::empty())
        }
    }

    /// [O8-3] The membership state against the shadow log: the effective membership is the last configuration entry
    /// of the log, the committed one the configuration entry before it (or the same), each at its index, and at index
    /// 0 (the initialization entry) the initial configuration.
    pub open spec fn mem_ok(&self) -> bool {
        self.mem_ok_log(self.gs.log_g@)
    }

    /// `mem_ok` against a given shadow log (a restart's: the durable prefix, K row 52).
    pub open spec fn mem_ok_log(&self, g: Seq<LLogEntry>) -> bool {
        let u = self.universe();
        let e = *self.membership_state.effective;
        let m = *self.membership_state.committed;
        let ke = self.eff_index();
        let kc = self.com_index();
        &&& 0 <= kc <= ke <= g.len()
        &&& e.log_id is Some ==> mem_wf(u, e.membership)
        &&& m.log_id is Some ==> mem_wf(u, m.membership)
        &&& ke >= 1 ==> g[ke - 1].change == mem_change(u, e.membership)
        &&& kc >= 1 ==> g[kc - 1].change == mem_change(u, m.membership)
        &&& e.log_id is None ==> mem_empty(e.membership) && m.log_id is None   // [O8-3c] no membership entry yet: none at all
        &&& m.log_id is None ==> mem_empty(m.membership)
        &&& (ke == 0 && e.log_id is Some) ==> mem_view(u, e.membership) == (self.gc().init_config, Set::<int>::empty())
        &&& (kc == 0 && m.log_id is Some) ==> mem_view(u, m.membership) == (self.gc().init_config, Set::<int>::empty())
        &&& forall|p: int| #![trigger g[p]] ke <= p < g.len() ==> g[p].change is NoChange
        &&& forall|p: int| #![trigger g[p]] kc <= p < ke - 1 ==> g[p].change is NoChange
    }
}

impl RaftState {
    /// [O8-3] Under the static gate (no configuration entry in the shadow log) the effective membership is the
    /// initialization entry's (or none): the active configuration is the initial one.
    pub proof fn lemma_gate_conf(&self)
        requires self.mem_ok(), self.gate_log(),
        ensures self.eff_index() == 0, self.com_index() == 0, self.active_conf() == (self.gc().init_config, Set::<int>::empty()),
    {
        let g = self.gs.log_g@;
        let ke = self.eff_index();
        let kc = self.com_index();
        if ke >= 1 { assert(g[ke - 1].change is NoChange); }
        if kc >= 1 { assert(g[kc - 1].change is NoChange); }
    }

    /// [O8-3d] A membership kept (or committed) over the same log, or the log extended by entries that change no
    /// configuration: `mem_ok`, and the same active configuration.
    pub proof fn lemma_mem_keep(a: RaftState, b: RaftState)
        requires
            a.mem_ok(),
            mem_frame(a.membership_state, b.membership_state),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            a.gs.log_g@.len() <= b.gs.log_g@.len(),
            forall|p: int| #![trigger b.gs.log_g@[p]] 0 <= p < a.gs.log_g@.len() ==> b.gs.log_g@[p] == a.gs.log_g@[p],
            forall|p: int| #![trigger b.gs.log_g@[p]] a.gs.log_g@.len() <= p < b.gs.log_g@.len() ==> b.gs.log_g@[p].change is NoChange,
        ensures
            b.mem_ok(), b.active_conf() == a.active_conf(), b.eff_index() == a.eff_index(),
    {
        let g = a.gs.log_g@;
        let g2 = b.gs.log_g@;
        let ke = a.eff_index();
        if ke >= 1 { assert(g2[ke - 1] == g[ke - 1]); }
        if a.com_index() >= 1 { assert(g2[a.com_index() - 1] == g[a.com_index() - 1]); }
        assert forall|p: int| #![trigger g2[p]] ke <= p < g2.len() implies g2[p].change is NoChange by {
            if p < g.len() { assert(g2[p] == g[p]); }
        }
        assert forall|p: int| #![trigger g2[p]] b.com_index() <= p < b.eff_index() - 1 implies g2[p].change is NoChange by {
            assert(g2[p] == g[p]);
        }
    }

    /// [O8-3] Under the gate, a snapshot's membership at the initialization entry (or none) installed over a log with
    /// no configuration entry: `mem_ok`, and the initial configuration active.
    pub proof fn lemma_mem_snap_gate(a: RaftState, b: RaftState, sm: StoredOf)
        requires
            a.mem_ok(), a.gate_log(),
            mem_snap(a.membership_state, b.membership_state, sm),
            sm.log_id matches Some(l) && l.index == 0,
            mem_wf(a.universe(), sm.membership) && mem_view(a.universe(), sm.membership) == (a.gc().init_config, Set::<int>::empty()),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            forall|p: int| #![trigger b.gs.log_g@[p]] 0 <= p < b.gs.log_g@.len() ==> b.gs.log_g@[p].change is NoChange,
        ensures
            b.mem_ok(), b.eff_index() == 0, b.active_conf() == (a.gc().init_config, Set::<int>::empty()),
    {
        a.lemma_gate_conf();
        let u = a.universe();
        if stored_same(eff_of(b.membership_state), sm) { lemma_mem_same(u, eff_of(b.membership_state).membership, sm.membership); }
        if stored_same(com_of(b.membership_state), sm) { lemma_mem_same(u, com_of(b.membership_state).membership, sm.membership); }
    }

    /// [O8-3] Under the gate, a membership kept (or committed, or reverted to the committed one) keeps `mem_ok`
    /// whatever the log becomes.
    pub proof fn lemma_mem_ok_gate(a: RaftState, b: RaftState)
        requires
            a.mem_ok(), a.gate_log(), b.gate_log(),
            mem_frame(a.membership_state, b.membership_state) || mem_revert(a.membership_state, b.membership_state),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
        ensures
            b.mem_ok(), b.eff_index() == 0, b.active_conf() == a.active_conf(),
            a.active_conf() == (a.gc().init_config, Set::<int>::empty()),
    {
        a.lemma_gate_conf();
        let g = b.gs.log_g@;
        assert forall|p: int| #![trigger g[p]] 0 <= p < g.len() implies g[p].change is NoChange by {}
    }
}

impl RaftState {
    /// [O8-3c] A member (of the effective membership, or a voter of the committed one) has a membership entry: the
    /// effective membership has a log id.
    pub proof fn lemma_member_eff_some(&self, id: u64)
        requires self.mem_ok(),
            self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id),
        ensures (*self.membership_state.effective).log_id is Some,
    {
        if (*self.membership_state.effective).log_id is None {
            assert(eff_mem(*self).nodes@ =~= Map::<u64, crate::ports::openraft::EmptyNode>::empty());
            assert(!self.membership_state.contains_spec(id));
            assert(com_of(self.membership_state).membership.configs.len() == 0);
        }
    }

    /// [O8-3c] A quorum set that is the effective membership: its view is the active configuration.
    pub proof fn lemma_qs_conf(&self, qs: crate::ports::openraft::proposer::LeaderQuorumSet)
        requires self.mem_ok(), qs_ok(qs, *self),
        ensures mem_wf(self.universe(), *qs), mem_view(self.universe(), *qs) == self.active_conf(),
    {
        lemma_mem_same(self.universe(), qs_mem(qs), eff_mem(*self));
    }
}

} // verus!
