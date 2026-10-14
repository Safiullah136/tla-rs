//! [port, A3] The ghost-log coupling of the raft-rs port. Port-owned file
//! (audit section 4.0), no raft-rs counterpart.
//!
//! What lives here:
//! - the views: how a wire `Message` reads as the spec's `LRaftMessage`
//!   (pre-audit section 2.1) and how a `Raft` reads as the spec's `LState`
//!   (`state_view`, pre-audit section 1: V1 votes / V2 match / V3 next are
//!   ghost fields of `Raft`, frozen by role);
//! - the handler-boundary invariant `inv`: the ghost log replays to the
//!   state view (`coupled`), the closed prefix refines the spec (`log_inv`),
//!   the log is fully closed and well formed, the ghost constants agree with
//!   the configuration (`c_bound`), the first-submission gate holds
//!   (`gate`), and every message queued for the wire is a copy of a `Send`
//!   in the log (`wire_ok`, emission rule E1);
//! - the ghost-only operations (open_recv / open_tick / ghost_set /
//!   ghost_send / close_seg): instrumentation's own additions next to the
//!   port's statements, never replacing them (the instrumentation
//!   principle of implementation/Raft/ghost_log_exp.rs);
//! - the base case: a fresh node (`RawNode::new_gated`) replays the empty
//!   log to its own view, i.e. LInit.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::ghost_log_wire::WireView; // [A14 T1] the send rule's wire view
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::ghost_log::{
    Entry as GEntry, ActionLabel, LogField, LogValue, replay, apply_set, init_state, log_inv,
    fully_closed, wf as log_wf, seg_state, seg_sends, seg_trigger, action_holds, label_compatible,
    is_opener, lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_empty_log_refines,
    routed, seg_dsts_ok, dst_ok, lemma_routed_empty, lemma_routed_push_non_close, lemma_routed_push_close,
    last_boundary, group_trigger, lemma_no_send_entries, lemma_last_boundary_push_non_close,
};
use crate::ports::raftrs::eraftpb::{Message, MessageType, ConfState, Snapshot};
use crate::ports::raftrs::alpha::{value_view, entry_value_view, entry_value, entry_change, change_view, ents_view, entry_view, gated_entry, gated_cc, gated_cc_view, cc_v2_view, is_conf_type, log_entry_of, lemma_change_view, simple_shape, leave_shape, enter_shape, adds_of, removes_of};
use crate::ports::raftrs::eraftpb::{ConfChangeV2, ConfChangeType};
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX, INVALID_ID};
use crate::ports::raftrs::ProgressState;
use crate::ports::raftrs::confchange::MapChangeType;
use crate::ports::raftrs::tracker::fresh_progress_ok;
use crate::ports::raftrs::storage::Storage;

verus! {


broadcast use crate::ports::raftrs::raft_log::RaftLog::lemma_view_idem, // [A14 H3] the view over a view is the view
    crate::ports::raftrs::certs::lemma_certs_push_auto, // [A11] a push keeps the persistence chain
    crate::ports::raftrs::certs::lemma_marks_kept_push_auto, // [A14 H2] and the last certificate
    crate::ports::raftrs::outputs::lemma_read_outs_push_auto; // [A13 F2] and every read output's witness

/// Every send of the open segment goes to `d` (the routing ticket a close
/// discharges: a response segment's sends all go back to the group's sender).
pub open spec fn seg_sends_to(log: Seq<GEntry>, d: int) -> bool {
    forall|t: int| last_boundary(log) <= t < log.len() && (#[trigger] log[t]) is Send ==> log[t]->Send_0 == d
}

// ---------------------------------------------------------------
// Message view (pre-audit section 2.1)
// ---------------------------------------------------------------

/// The wire message types the spec models. Everything else is either local
/// (MsgHup / MsgBeat / MsgPropose / MsgUnreachable, never on the wire) or
/// outside the first-submission gate (`gated_msg_type_spec`).
pub open spec fn modeled_msg_type(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgAppend
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgHeartbeat
    ||| t == MessageType::MsgHeartbeatResponse
    // [A7] pre-vote: the request and the refusal read as the CommitInfo they
    // carry (spec LShareCommit); a grant carries nothing (`msg_view_count` 0)
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestPreVoteResponse
    // [A8] a read answer (spec ReadIndexResp); the probe and the echo ride the
    // heartbeat and its response as their second component (`msg_view_at`)
    ||| t == MessageType::MsgReadIndexResp
    // [A10] a snapshot (spec Snapshot: LSendSnapshot / LInstallSnapshot)
    ||| t == MessageType::MsgSnapshot
}

/// A wire message as the spec sees it. A heartbeat is an AppendEntries with
/// no entry and prev 0/0 (LFollowerHeartbeat); a heartbeat response is a
/// successful AppendResponse reporting nothing (match 0). An append with an
/// entry carries that entry's own term and value (the spec's payload).
pub use crate::ports::raftrs::rankidx::{rank, unrank, idx_view}; // [A11] moved out (the persistence certificates name `rank`)

/// [A9] The index view of a subset of the voters lies inside the (static)
/// configuration: the server indices 0..N-1.
pub proof fn lemma_idx_view_in_config(universe: Set<u64>, s: Set<u64>)
    requires s.subset_of(universe),
    ensures
        idx_view(universe, s).subset_of(Set::<int>::range(0, universe.len() as int)),
        idx_view(universe, s).intersect(Set::<int>::range(0, universe.len() as int)) =~= idx_view(universe, s),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(universe, s).contains(y)
        implies Set::<int>::range(0, universe.len() as int).contains(y) by {
        let x = choose|x: u64| #![auto] s.contains(x) && y == rank(universe, x);
        lemma_rank_bounds(universe, x);
    }
}

/// [A9] The index view is monotone: a subset's indices lie inside the
/// superset's, and meet them in themselves.
pub proof fn lemma_idx_view_subset(universe: Set<u64>, s: Set<u64>, t: Set<u64>)
    requires s.subset_of(t), t.subset_of(universe),
    ensures
        idx_view(universe, s).subset_of(idx_view(universe, t)),
        idx_view(universe, s).intersect(idx_view(universe, t)) =~= idx_view(universe, s),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(universe, s).contains(y)
        implies idx_view(universe, t).contains(y) by {
        let x = choose|x: u64| #![auto] s.contains(x) && y == rank(universe, x);
        assert(t.contains(x));
    }
}

/// [A9] The index view of a removal is the removal of the index (ranks are
/// injective on the universe).
pub proof fn lemma_idx_view_remove(u: Set<u64>, s: Set<u64>, id: u64)
    requires s.subset_of(u), u.contains(id),
    ensures idx_view(u, s.remove(id)) == idx_view(u, s).remove(rank(u, id)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(u, s.remove(id)).contains(y) implies idx_view(u, s).remove(rank(u, id)).contains(y) by {
        let x = choose|x: u64| #![auto] s.remove(id).contains(x) && y == rank(u, x);
        assert(s.contains(x) && x != id);
        assert(idx_view(u, s).contains(y));
        lemma_rank_injective(u, x, id);
    }
    assert forall|y: int| #![auto] idx_view(u, s).remove(rank(u, id)).contains(y) implies idx_view(u, s.remove(id)).contains(y) by {
        let x = choose|x: u64| #![auto] s.contains(x) && y == rank(u, x);
        assert(x != id);
        assert(s.remove(id).contains(x));
    }
    assert(idx_view(u, s.remove(id)) =~= idx_view(u, s).remove(rank(u, id)));
}

/// [A10] The shape of a `ConfState` a gated tracker produces (`conf_shape_ok`, as
/// raft-rs's `to_conf_state` writes it): there is a voter, learners are no voters,
/// staged learners are outgoing voters only and not yet learners, and a stable
/// configuration stages nothing and leaves nothing automatically.
pub open spec fn cs_shape_ok(cs: ConfState) -> bool {
    let inc = cs.voters@.to_set();
    let out = cs.voters_outgoing@.to_set();
    let l = cs.learners@.to_set();
    let ln = cs.learners_next@.to_set();
    &&& inc.len() > 0
    &&& l.disjoint(inc) && l.disjoint(out)
    &&& ln.subset_of(out) && ln.disjoint(inc) && ln.disjoint(l)
    &&& out == Set::<u64>::empty() ==> ln == Set::<u64>::empty() && !cs.auto_leave
}

/// [A11-2] No id a `ConfState` names is 0 (raft-rs's "no node"): what the Changer's
/// steps require of each change (`simple_gated`, `enter_joint_gated`).
pub open spec fn cs_ids_nonzero(cs: ConfState) -> bool {
    &&& forall|k: int| 0 <= k < cs.voters@.len() ==> #[trigger] cs.voters@[k] != 0
    &&& forall|k: int| 0 <= k < cs.voters_outgoing@.len() ==> #[trigger] cs.voters_outgoing@[k] != 0
    &&& forall|k: int| 0 <= k < cs.learners@.len() ==> #[trigger] cs.learners@[k] != 0
    &&& forall|k: int| 0 <= k < cs.learners_next@.len() ==> #[trigger] cs.learners_next@[k] != 0
}

/// [A11-2] A `ConfState` whose ids are nodes of a universe without node 0 is zero-free.
pub proof fn lemma_cs_ids_nonzero_of_universe(u: Set<u64>, cs: ConfState)
    requires !u.contains(INVALID_ID),
        cs.voters@.to_set().subset_of(u), cs.voters_outgoing@.to_set().subset_of(u),
        cs.learners@.to_set().subset_of(u), cs.learners_next@.to_set().subset_of(u),
    ensures cs_ids_nonzero(cs),
{
    assert forall|k: int| 0 <= k < cs.voters@.len() implies #[trigger] cs.voters@[k] != 0 by { assert(cs.voters@.to_set().contains(cs.voters@[k])); }
    assert forall|k: int| 0 <= k < cs.voters_outgoing@.len() implies #[trigger] cs.voters_outgoing@[k] != 0 by { assert(cs.voters_outgoing@.to_set().contains(cs.voters_outgoing@[k])); }
    assert forall|k: int| 0 <= k < cs.learners@.len() implies #[trigger] cs.learners@[k] != 0 by { assert(cs.learners@.to_set().contains(cs.learners@[k])); }
    assert forall|k: int| 0 <= k < cs.learners_next@.len() implies #[trigger] cs.learners_next@[k] != 0 by { assert(cs.learners_next@.to_set().contains(cs.learners_next@[k])); }
}

/// [A11-2] No entry of `v` is 0.
pub fn vec_nonzero(v: &Vec<u64>) -> (r: bool)
    ensures r == (forall|k: int| 0 <= k < v@.len() ==> #[trigger] v@[k] != 0),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v.len(), forall|k: int| 0 <= k < i ==> #[trigger] v@[k] != 0,
        decreases v.len() - i,
    {
        if v[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// [A11-2] Whether `x` is one of `v`'s entries.
pub fn vec_has(v: &Vec<u64>, x: u64) -> (r: bool)
    ensures r == v@.contains(x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v.len(), forall|j: int| 0 <= j < i ==> v@[j] != x,
        decreases v.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// [A11-2] `cs_shape_ok` decided in exec: what the constructor checks of a stored
/// `ConfState` before it restores the configuration from it (raft-rs's changer would
/// refuse a malformed one entry by entry).
pub fn cs_shape_check(cs: &ConfState) -> (r: bool)
    ensures r ==> cs_shape_ok(*cs) && cs_ids_nonzero(*cs),
{
    if cs.voters.len() == 0 {
        return false;
    }
    if !vec_nonzero(&cs.voters) || !vec_nonzero(&cs.voters_outgoing) || !vec_nonzero(&cs.learners) || !vec_nonzero(&cs.learners_next) {
        return false;
    }
    let mut i: usize = 0;
    while i < cs.learners.len()
        invariant i <= cs.learners.len(),
            forall|j: int| 0 <= j < i ==> !cs.voters@.contains(#[trigger] cs.learners@[j]) && !cs.voters_outgoing@.contains(cs.learners@[j]),
        decreases cs.learners.len() - i,
    {
        let l = cs.learners[i];
        if vec_has(&cs.voters, l) || vec_has(&cs.voters_outgoing, l) {
            return false;
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < cs.learners_next.len()
        invariant k <= cs.learners_next.len(),
            forall|j: int| 0 <= j < k ==> cs.voters_outgoing@.contains(#[trigger] cs.learners_next@[j])
                && !cs.voters@.contains(cs.learners_next@[j]) && !cs.learners@.contains(cs.learners_next@[j]),
        decreases cs.learners_next.len() - k,
    {
        let x = cs.learners_next[k];
        if !vec_has(&cs.voters_outgoing, x) || vec_has(&cs.voters, x) || vec_has(&cs.learners, x) {
            return false;
        }
        k += 1;
    }
    if cs.voters_outgoing.len() == 0 && (cs.learners_next.len() > 0 || cs.auto_leave) {
        return false;
    }
    proof {
        let inc = cs.voters@.to_set();
        let out = cs.voters_outgoing@.to_set();
        let l = cs.learners@.to_set();
        let ln = cs.learners_next@.to_set();
        assert(inc.contains(cs.voters@[0]));
        if inc.len() == 0 { inc.lemma_len0_is_empty(); }
        assert forall|x: u64| l.contains(x) implies !inc.contains(x) && !out.contains(x) by {
            let j = choose|j: int| 0 <= j < cs.learners@.len() && cs.learners@[j] == x;
        }
        assert forall|x: u64| ln.contains(x) implies out.contains(x) && !inc.contains(x) && !l.contains(x) by {
            let j = choose|j: int| 0 <= j < cs.learners_next@.len() && cs.learners_next@[j] == x;
        }
        if out == Set::<u64>::empty() {
            assert(cs.voters_outgoing@.len() == 0) by { if cs.voters_outgoing@.len() > 0 { assert(out.contains(cs.voters_outgoing@[0])); } }
            assert(ln =~= Set::<u64>::empty());
        }
    }
    true
}

/// [A10] A configuration (raft-rs `ConfState`) is the one a log prefix yields (the
/// spec's `prefix_config`), with every id in the universe (the static index space).
pub open spec fn conf_state_matches(u: Set<u64>, c: LConstants, cs: ConfState, prefix: Seq<LLogEntry>) -> bool {
    &&& cs.voters@.to_set().subset_of(u)
    &&& cs.voters_outgoing@.to_set().subset_of(u)
    &&& cs.learners@.to_set().subset_of(u)
    &&& cs.learners_next@.to_set().subset_of(u)
    &&& idx_view(u, cs.voters@.to_set()) == prefix_config(c, prefix).0
    &&& idx_view(u, cs.voters_outgoing@.to_set()) == prefix_config(c, prefix).1
}

/// [A10 B40] A snapshot as the boundary admits it (`step_pre` for MsgSnapshot,
/// the gate for a pending one): the wire half (`snapshot_ok_wire`, decided by
/// `valid_incoming`) and the ghost half (`snapshot_ok_ghost`, the caller's:
/// the composition instantiates it from the sender's log).
pub open spec fn snapshot_ok(u: Set<u64>, c: LConstants, s: Snapshot) -> bool {
    &&& snapshot_ok_wire(s)
    &&& snapshot_ok_ghost(u, c, s)
}

/// [A10 B40] What the wire says of a snapshot: a real position with a real term
/// (a leader's entries have terms from 1), room for `+ 1`, and a configuration.
pub open spec fn snapshot_ok_wire(s: Snapshot) -> bool {
    &&& s.spec_metadata().index >= 1
    &&& s.spec_metadata().index < u64::MAX
    &&& s.spec_metadata().term >= 1
    &&& s.spec_metadata().conf_state is Some
}

/// [A10 B40] What only the sender knows of a snapshot: its ghost prefix describes
/// it (`prefix_ok`), its configuration is the prefix's and has a shape raft-rs's
/// `Changer` restores (`cs_shape_ok`).
pub open spec fn snapshot_ok_ghost(u: Set<u64>, c: LConstants, s: Snapshot) -> bool {
    &&& s.prefix_ok()
    &&& s.spec_metadata().conf_state is Some ==> {
        &&& conf_state_matches(u, c, s.spec_metadata().conf_state.unwrap(), s.prefix@)
        &&& cs_shape_ok(s.spec_metadata().conf_state.unwrap())
    }
}

/// [A10] A log with no configuration entry yields the initial configuration
/// (`prefix_config` folds `config_after` / `outgoing_after` over no change).
pub proof fn lemma_prefix_config_conf_free(c: LConstants, log: Seq<LLogEntry>)
    requires log_conf_free(log, 0, log.len() as int),
    ensures prefix_config(c, log).0 == c.init_config, prefix_config(c, log).1 == Set::<int>::empty(),
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        assert(log_conf_free(d, 0, d.len() as int)) by {
            assert forall|i: int| 0 < i <= d.len() && 1 <= i <= d.len() implies (#[trigger] d[i - 1]).change is NoChange by {
                assert(d[i - 1] == log[i - 1]);
            }
        }
        lemma_prefix_config_conf_free(c, d);
        assert(log.last().change is NoChange);
    }
}

/// [A10] Above its last configuration entry a log has none (the spec's
/// `last_conf_index`; restated on `log_conf_free` for the port, whose bench
/// build does not carry the proof modules' `lemma_last_conf_index_facts`).
pub proof fn lemma_last_conf_index_free(log: Seq<LLogEntry>)
    ensures 0 <= last_conf_index(log) <= log.len(), log_conf_free(log, last_conf_index(log), log.len() as int),
    decreases log.len(),
{
    if log.len() > 0 {
        let n = log.len() as int;
        if log.last().change is NoChange {
            let d = log.drop_last();
            lemma_last_conf_index_free(d);
            assert(last_conf_index(log) == last_conf_index(d));
            assert forall|i: int| last_conf_index(log) < i <= n && 1 <= i <= n implies (#[trigger] log[i - 1]).change is NoChange by {
                if i < n { assert(d[i - 1] == log[i - 1]); assert(d[i - 1].change is NoChange); }
                else { assert(log[i - 1] == log.last()); }
            }
        } else {
            assert(last_conf_index(log) == n);
        }
    }
}

/// [A10] Two subsets of the universe with the same index view are the same set
/// (ranks are injective on the universe).
pub proof fn lemma_idx_view_eq_subset(u: Set<u64>, a: Set<u64>, b: Set<u64>)
    requires a.subset_of(u), b.subset_of(u), idx_view(u, a) == idx_view(u, b),
    ensures a == b,
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|x: u64| a.contains(x) implies b.contains(x) by {
        lemma_idx_view_contains(u, a, x);
        assert(idx_view(u, b).contains(rank(u, x)));
        let y = choose|y: u64| #[trigger] b.contains(y) && rank(u, x) == rank(u, y);
        if y != x { lemma_rank_injective(u, x, y); }
    }
    assert forall|x: u64| b.contains(x) implies a.contains(x) by {
        lemma_idx_view_contains(u, b, x);
        assert(idx_view(u, a).contains(rank(u, x)));
        let y = choose|y: u64| #[trigger] a.contains(y) && rank(u, x) == rank(u, y);
        if y != x { lemma_rank_injective(u, x, y); }
    }
    assert(a =~= b);
}

/// [A9] No configuration entry in the index interval (lo, hi] of a log
/// (the spec's `no_conf_entry_in`, on the log alone: what the gate states,
/// so that a write to any other field leaves it untouched).
pub open spec fn log_conf_free(log: Seq<LLogEntry>, lo: int, hi: int) -> bool {
    forall|i: int| lo < i <= hi && 1 <= i <= log.len() ==> (#[trigger] log[i - 1]).change is NoChange
}

pub proof fn lemma_log_conf_free_iff(s: LState, lo: int, hi: int)
    ensures no_conf_entry_in(s, lo, hi) <==> log_conf_free(s.log, lo, hi),
{
    if no_conf_entry_in(s, lo, hi) {
        assert forall|i: int| lo < i <= hi && 1 <= i <= s.log.len() implies (#[trigger] s.log[i - 1]).change is NoChange by {
            assert(!conf_entry_at(s, i));
        }
    }
    if log_conf_free(s.log, lo, hi) {
        assert forall|i: int| lo < i <= hi && i <= s.log.len() implies !#[trigger] conf_entry_at(s, i) by {
            if 1 <= i { assert(s.log[i - 1].change is NoChange); }
        }
    }
}

/// [A9] The proposal contract's body, opaque: it is unfolded only where the
/// proposal is inspected (`step_leader`'s MsgPropose arm), not in the
/// dispatcher `step` (a pinned-release rlimit cliff, 2026-09-24).
#[verifier::opaque]
pub open spec fn propose_in_universe_of(u: Set<u64>, m: Message) -> bool {
    (m.msg_type == MessageType::MsgPropose && m.entries@.len() > 0 && is_conf_type(m.entries@[0].entry_type)) ==>
        gated_entry(u, m.entries@[0].entry_type, m.entries@[0].data@)
}

/// [A9] Two conf-free intervals cover their union.
pub proof fn lemma_log_conf_free_join(log: Seq<LLogEntry>, lo: int, mid: int, hi: int)
    requires log_conf_free(log, lo, mid), log_conf_free(log, mid, hi),
    ensures log_conf_free(log, lo, hi),
{
    assert forall|i: int| lo < i <= hi && 1 <= i <= log.len() implies (#[trigger] log[i - 1]).change is NoChange by {
        if i <= mid { assert(lo < i <= mid); } else { assert(mid < i <= hi); }
    }
}

/// [A9] A conf-free interval's sub-intervals are conf-free.
pub proof fn lemma_log_conf_free_sub(log: Seq<LLogEntry>, lo: int, hi: int, lo2: int, hi2: int)
    requires log_conf_free(log, lo, hi), lo <= lo2, hi2 <= hi,
    ensures log_conf_free(log, lo2, hi2),
{
}

/// [A9] A conf-free interval of a log is one of any log agreeing with it there.
pub proof fn lemma_log_conf_free_agree(log1: Seq<LLogEntry>, log2: Seq<LLogEntry>, lo: int, hi: int)
    requires log_conf_free(log1, lo, hi),
        forall|i: int| lo < i <= hi && 1 <= i <= log2.len() ==> i <= log1.len() && #[trigger] log2[i - 1] == log1[i - 1],
    ensures log_conf_free(log2, lo, hi),
{
}

/// [A9] The index view of an intersection is the intersection of the views
/// (ranks are injective on the universe).
pub proof fn lemma_idx_view_intersect(u: Set<u64>, a: Set<u64>, b: Set<u64>)
    requires a.subset_of(u), b.subset_of(u),
    ensures idx_view(u, a.intersect(b)) == idx_view(u, a).intersect(idx_view(u, b)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(u, a.intersect(b)).contains(y) implies idx_view(u, a).intersect(idx_view(u, b)).contains(y) by {
        let x = choose|x: u64| #![auto] a.intersect(b).contains(x) && y == rank(u, x);
        assert(a.contains(x) && b.contains(x));
    }
    assert forall|y: int| #![auto] idx_view(u, a).intersect(idx_view(u, b)).contains(y) implies idx_view(u, a.intersect(b)).contains(y) by {
        let x = choose|x: u64| #![auto] a.contains(x) && y == rank(u, x);
        let z = choose|z: u64| #![auto] b.contains(z) && y == rank(u, z);
        if x != z { lemma_rank_injective(u, x, z); }
        assert(a.intersect(b).contains(x));
    }
    assert(idx_view(u, a.intersect(b)) =~= idx_view(u, a).intersect(idx_view(u, b)));
}

/// [A9-2] The index view of a union is the union of the views (no injectivity
/// needed: a rank in either view is the rank of a member of either set).
pub proof fn lemma_idx_view_union(u: Set<u64>, a: Set<u64>, b: Set<u64>)
    ensures idx_view(u, a.union(b)) == idx_view(u, a).union(idx_view(u, b)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(u, a.union(b)).contains(y) implies idx_view(u, a).union(idx_view(u, b)).contains(y) by {
        let x = choose|x: u64| #![auto] a.union(b).contains(x) && y == rank(u, x);
        if a.contains(x) { assert(idx_view(u, a).contains(y)); } else { assert(idx_view(u, b).contains(y)); }
    }
    assert forall|y: int| #![auto] idx_view(u, a).union(idx_view(u, b)).contains(y) implies idx_view(u, a.union(b)).contains(y) by {
        if idx_view(u, a).contains(y) {
            let x = choose|x: u64| #![auto] a.contains(x) && y == rank(u, x);
            assert(a.union(b).contains(x));
        } else {
            let x = choose|x: u64| #![auto] b.contains(x) && y == rank(u, x);
            assert(a.union(b).contains(x));
        }
    }
    assert(idx_view(u, a.union(b)) =~= idx_view(u, a).union(idx_view(u, b)));
}

/// [A9-2] The configuration's shape carries over to a tracker with the same
/// configuration and the same table keys.
pub proof fn lemma_conf_shape_carry(pre: &crate::ports::raftrs::ProgressTracker, post: &crate::ports::raftrs::ProgressTracker)
    requires pre.conf_shape_ok(), post.conf == pre.conf, post.progress@.dom() == pre.progress@.dom(),
    ensures post.conf_shape_ok(),
{
    assert(post.tracked_ids() == pre.tracked_ids());
}

/// [A9-2] The index view of a difference is the difference of the views (ranks
/// are injective on the universe).
pub proof fn lemma_idx_view_difference(u: Set<u64>, a: Set<u64>, b: Set<u64>)
    requires a.subset_of(u), b.subset_of(u),
    ensures idx_view(u, a.difference(b)) == idx_view(u, a).difference(idx_view(u, b)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(u, a.difference(b)).contains(y) implies idx_view(u, a).difference(idx_view(u, b)).contains(y) by {
        let x = choose|x: u64| #![auto] a.difference(b).contains(x) && y == rank(u, x);
        assert(idx_view(u, a).contains(y));
        if idx_view(u, b).contains(y) {
            let z = choose|z: u64| #![auto] b.contains(z) && y == rank(u, z);
            if x != z { lemma_rank_injective(u, x, z); }
            assert(b.contains(x));
        }
    }
    assert forall|y: int| #![auto] idx_view(u, a).difference(idx_view(u, b)).contains(y) implies idx_view(u, a.difference(b)).contains(y) by {
        let x = choose|x: u64| #![auto] a.contains(x) && y == rank(u, x);
        assert(!b.contains(x));
        assert(a.difference(b).contains(x));
    }
    assert(idx_view(u, a.difference(b)) =~= idx_view(u, a).difference(idx_view(u, b)));
}

/// [A9-2] Disjoint sets have disjoint index views.
pub proof fn lemma_idx_view_disjoint(u: Set<u64>, a: Set<u64>, b: Set<u64>)
    requires a.subset_of(u), b.subset_of(u), a.disjoint(b),
    ensures idx_view(u, a).disjoint(idx_view(u, b)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|y: int| #![auto] idx_view(u, a).contains(y) implies !idx_view(u, b).contains(y) by {
        let x = choose|x: u64| #![auto] a.contains(x) && y == rank(u, x);
        if idx_view(u, b).contains(y) {
            let z = choose|z: u64| #![auto] b.contains(z) && y == rank(u, z);
            if x != z { lemma_rank_injective(u, x, z); }
            assert(b.contains(x));
        }
    }
}

/// [A9-2] A set is empty exactly when its index view is.
pub proof fn lemma_idx_view_empty_iff(u: Set<u64>, s: Set<u64>)
    requires s.subset_of(u),
    ensures (idx_view(u, s) =~= Set::<int>::empty()) <==> s == Set::<u64>::empty(),
{
    lemma_idx_view_len(u, s);
    if s == Set::<u64>::empty() {
        assert(idx_view(u, s).len() == 0);
        idx_view(u, s).lemma_len0_is_empty();
    } else if idx_view(u, s) =~= Set::<int>::empty() {
        assert(idx_view(u, s).len() == 0);
        s.lemma_len0_is_empty();
    }
}

/// [A9] The universe has as many indices as ids.
pub proof fn lemma_config_view_len(universe: Set<u64>)
    ensures Set::<int>::range(0, universe.len() as int).len() == universe.len(),
{
    vstd::set_lib::range_set_properties::<int>(0, universe.len() as int);
}

/// A voter's rank is a valid server index.
pub proof fn lemma_rank_bounds(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures 0 <= rank(voters, id) < voters.len(),
{
    let below = voters.filter(|x: u64| x < id);
    assert(below.subset_of(voters.remove(id)));
    vstd::set_lib::lemma_len_subset(below, voters.remove(id));
    vstd::set::lemma_set_remove_len(voters, id);
}

/// Distinct voters have distinct ranks (the smaller one ranks strictly lower).
pub proof fn lemma_rank_injective(voters: Set<u64>, a: u64, b: u64)
    requires voters.contains(a), voters.contains(b), a != b,
    ensures rank(voters, a) != rank(voters, b),
{
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let ba = voters.filter(|x: u64| x < lo);
    let bb = voters.filter(|x: u64| x < hi);
    assert(ba.insert(lo).subset_of(bb));
    assert(!ba.contains(lo));
    vstd::set::lemma_set_insert_len(ba, lo);
    vstd::set_lib::lemma_len_subset(ba.insert(lo), bb);
}

pub proof fn lemma_unrank_rank(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures unrank(voters, rank(voters, id)) == id,
{
    let x = unrank(voters, rank(voters, id));
    assert(voters.contains(x) && rank(voters, x) == rank(voters, id));
    if x != id { lemma_rank_injective(voters, x, id); }
}

/// The ranks of a subset of the voters keep its cardinality.
pub proof fn lemma_idx_view_len(voters: Set<u64>, s: Set<u64>)
    requires s.subset_of(voters),
    ensures idx_view(voters, s).len() == s.len(),
{
    let f = |x: u64| rank(voters, x);
    assert(s.injective_on(f)) by {
        assert forall|a: u64, b: u64| s.contains(a) && s.contains(b) && f(a) == f(b) implies a == b by {
            if a != b { lemma_rank_injective(voters, a, b); }
        }
    }
    vstd::set_lib::lemma_map_size(s, idx_view(voters, s), f);
}

/// The voters' ranks are exactly the server indices 0..N-1.
pub proof fn lemma_idx_view_range(voters: Set<u64>)
    ensures idx_view(voters, voters) == Set::<int>::range(0, voters.len() as int),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let n = voters.len() as int;
    let img = idx_view(voters, voters);
    let rg = Set::<int>::range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(img.subset_of(rg)) by {
        assert forall|y: int| img.contains(y) implies rg.contains(y) by {
            let x = choose|x: u64| #[trigger] voters.contains(x) && y == rank(voters, x);
            lemma_rank_bounds(voters, x);
        }
    }
    lemma_idx_view_len(voters, voters);
    assert(rg.len() == n) by { vstd::set_lib::lemma_int_range(0, n); }
    assert(img =~= rg) by {
        if exists|y: int| rg.contains(y) && !img.contains(y) {
            let y = choose|y: int| rg.contains(y) && !img.contains(y);
            vstd::set::lemma_set_insert_len(img, y);
            vstd::set_lib::lemma_len_subset(img.insert(y), rg);
        }
    }
}

pub proof fn lemma_idx_view_contains(voters: Set<u64>, s: Set<u64>, x: u64)
    requires s.contains(x),
    ensures idx_view(voters, s).contains(rank(voters, x)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
}

/// Inserting a voter into a set inserts its rank into the index view.
pub proof fn lemma_idx_view_insert(voters: Set<u64>, s: Set<u64>, x: u64)
    ensures idx_view(voters, s.insert(x)) == idx_view(voters, s).insert(rank(voters, x)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let f = |v: u64| rank(voters, v);
    let s1 = s.insert(x);
    assert forall|y: int| #[trigger] idx_view(voters, s1).contains(y) implies idx_view(voters, s).insert(rank(voters, x)).contains(y) by {
        let a = choose|a: u64| s1.contains(a) && y == f(a);
        if a != x {
            assert(s.contains(a));
            assert(idx_view(voters, s).contains(y));
        }
    };
    assert forall|y: int| #[trigger] idx_view(voters, s).insert(rank(voters, x)).contains(y) implies idx_view(voters, s1).contains(y) by {
        if idx_view(voters, s).contains(y) {
            let a = choose|a: u64| s.contains(a) && y == f(a);
            assert(s1.contains(a));
            assert(idx_view(voters, s1).contains(y));
        } else {
            assert(y == rank(voters, x));
            assert(s1.contains(x));
            assert(idx_view(voters, s1).contains(y));
        }
    };
    assert(idx_view(voters, s1) =~= idx_view(voters, s).insert(rank(voters, x)));
}

/// The forward / reverse maps between raft ids and index-space keys.
pub open spec fn rank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |x: u64| rank(voters, x) as u64
}

pub open spec fn unrank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |k: u64| unrank(voters, k as int)
}

/// A rank never exceeds the id it ranks (there are at most `id` ids below it),
/// so it fits a u64.
pub proof fn lemma_rank_le_id(voters: Set<u64>, id: u64)
    ensures rank(voters, id) <= id,
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let below = voters.filter(|x: u64| x < id);
    let f = |x: u64| x as int;
    let img = below.map(f);
    let rg = Set::<int>::range(0, id as int);
    assert(below.injective_on(f));
    vstd::set_lib::lemma_map_size(below, img, f);
    assert(img.subset_of(rg)) by {
        assert forall|y: int| img.contains(y) implies rg.contains(y) by {
            let x = choose|x: u64| below.contains(x) && y == f(x);
        }
    }
    vstd::set_lib::lemma_len_subset(img, rg);
    vstd::set_lib::lemma_int_range(0, id as int);
}

/// A voter's key is in the index space and unranks back to the voter.
pub proof fn lemma_rank_key(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures
        rank_key(voters)(id) as int == rank(voters, id),
        unrank_key(voters)(rank_key(voters)(id)) == id,
{
    lemma_rank_bounds(voters, id);
    lemma_rank_le_id(voters, id);
    lemma_unrank_rank(voters, id);
    assert(rank_key(voters)(id) == rank(voters, id) as u64);
    assert(unrank_key(voters)(rank_key(voters)(id)) == unrank(voters, (rank(voters, id) as u64) as int));
}

/// The wire messages whose receipt opens a `Recv` group: the modeled types,
/// except a granted pre-vote answer, which has no component (raft-rs builds
/// it from a default message: no commit position, B24; the tally it feeds is
/// ghost-free).
pub open spec fn recv_modeled(m: Message) -> bool {
    modeled_msg_type(m.msg_type) && !(m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject)
}

/// The commit position a vote-type message carries, as the spec's CommitInfo
/// (LShareCommit's packet): the sender's term (a pre-vote request asks for
/// `term + 1`, so its sender is at `term - 1`), its commit index and that
/// entry's term. Component 1 of a vote request or answer, component 0 (all
/// there is) of a pre-vote request or refusal.
pub open spec fn ci_view(m: Message) -> LRaftMessage {
    LRaftMessage::CommitInfo {
        term: if m.msg_type == MessageType::MsgRequestPreVote { m.term - 1 } else { m.term as int },
        commit: m.commit as int,
        commit_term: m.commit_term as int,
    }
}

pub open spec fn msg_view(voters: Set<u64>, m: Message) -> LRaftMessage {
    if m.msg_type == MessageType::MsgRequestVote {
        LRaftMessage::RequestVote {
            term: m.term as int,
            candidate: rank(voters, m.from),
            last_log_index: m.index as int,
            last_log_term: m.log_term as int,
        }
    } else if m.msg_type == MessageType::MsgRequestVoteResponse {
        LRaftMessage::VoteResponse {
            term: m.term as int,
            granted: !m.reject,
            voter: rank(voters, m.from),
        }
    } else if m.msg_type == MessageType::MsgAppend {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
            value: if m.entries@.len() > 0 { entry_value(m.entries@[0]) } else { 0int },
            entry_change: if m.entries@.len() > 0 { entry_change(voters, m.entries@[0]) } else { LConfChange::NoChange },
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
            read_ctx: 0int,
        }
    } else if m.msg_type == MessageType::MsgHeartbeat {
        // [A8] a heartbeat carrying a read context is the probe of that read
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: 0int,
            prev_term: 0int,
            entry_term: 0int,
            value: 0int,
            entry_change: LConfChange::NoChange,
            has_entry: false,
            leader_commit: m.commit as int,
            read_ctx: if m.context@.len() > 0 { ctx_view(m.context@) } else { 0int },
        }
    } else if m.msg_type == MessageType::MsgAppendResponse {
        // a refusal's `index` is the rejected prev position (a hint for the
        // leader's backtrack), not a match claim: the spec's reject carries 0.
        // [A7] A success at index 0 claims nothing either (raft-rs's answer to a
        // stale leader under pre_vote / check_quorum, and its answer to an entry-less
        // append at prev 0): it reads as LRejectAppendEntries's refusal at 0.
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: !m.reject && m.index > 0,
            match_index: if m.reject { 0int } else { m.index as int },
            follower: rank(voters, m.from),
            read_ctx: 0int,
        }
    } else if m.msg_type == MessageType::MsgRequestPreVote || m.msg_type == MessageType::MsgRequestPreVoteResponse {
        // [A7] a pre-vote message is the commit position it carries (a grant
        // has no component at all: `msg_view_count`)
        ci_view(m)
    } else if m.msg_type == MessageType::MsgReadIndexResp {
        // [A8] a read answer: the read's context (its bytes, viewed injectively),
        // the read index, and the follower it goes to (the read's origin)
        LRaftMessage::ReadIndexResp {
            term: m.term as int,
            ctx: if m.entries@.len() > 0 { ctx_view(m.entries@[0].data@) } else { 0int },
            index: m.index as int,
            origin: rank(voters, m.to),
        }
    } else if m.msg_type == MessageType::MsgSnapshot {
        // [A10] a snapshot: its position and term, and (ghost) the log prefix it
        // stands for (a message without a snapshot reads as one at 0, which no
        // action accepts)
        if m.snapshot is Some {
            let s = m.snapshot.unwrap();
            LRaftMessage::Snapshot {
                term: m.term as int,
                index: s.spec_metadata().index as int,
                snap_term: s.spec_metadata().term as int,
                prefix: s.prefix@,
            }
        } else {
            LRaftMessage::Snapshot { term: m.term as int, index: 0int, snap_term: 0int, prefix: Seq::<LLogEntry>::empty() }
        }
    } else {
        // MsgHeartbeatResponse (and, vacuously, every unmodeled type)
        // [A8] a response carrying a read context is the echo of that read's probe
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: true,
            match_index: 0int,
            follower: rank(voters, m.from),
            read_ctx: if m.context@.len() > 0 { ctx_view(m.context@) } else { 0int },
        }
    }
}

/// [A8] V4: the i-th pending read of a `ReadOnly`, as the spec's record (see
/// `Raft::read_req_view`).
pub open spec fn read_req_view_of(ro: crate::ports::raftrs::read_only::ReadOnly, voters: Set<u64>, id: u64, i: int) -> LReadReq {
    let st = ro.status_at(i);
    LReadReq {
        ctx: ctx_view(ro.ctx_at(i)),
        read_index: st.index as int,
        has_origin: st.req.from != INVALID_ID && st.req.from != id,
        origin: rank(voters, st.req.from),
        acks: idx_view(voters, st.acks@),
    }
}

pub open spec fn reads_view_of(ro: crate::ports::raftrs::read_only::ReadOnly, voters: Set<u64>, id: u64) -> Seq<LReadReq> {
    Seq::new(ro.len() as nat, |i: int| read_req_view_of(ro, voters, id, i))
}

/// [A8] A read context as the spec's context (defined in `outputs.rs`, which the
/// broadcast of its lemma needs outside this module).
pub use crate::ports::raftrs::outputs::ctx_view;

pub proof fn lemma_ctx_view_nonneg(b: Seq<u8>)
    ensures ctx_view(b) >= 0, b.len() > 0 ==> ctx_view(b) >= 1,
    decreases b.len(),
{
    if b.len() > 0 { lemma_ctx_view_nonneg(b.drop_last()); }
}

pub proof fn lemma_ctx_view_injective(a: Seq<u8>, b: Seq<u8>)
    requires ctx_view(a) == ctx_view(b),
    ensures a == b,
    decreases a.len() + b.len(),
{
    lemma_ctx_view_nonneg(a);
    lemma_ctx_view_nonneg(b);
    if a.len() == 0 {
        assert(b.len() == 0);
        assert(a =~= b);
    } else if b.len() == 0 {
        assert(false);
    } else {
        let x = ctx_view(a.drop_last());
        let y = ctx_view(b.drop_last());
        let p = a.last() as int;
        let q = b.last() as int;
        assert(256 * x + p == 256 * y + q);
        assert(x == y);
        assert(p == q);
        lemma_ctx_view_injective(a.drop_last(), b.drop_last());
        assert(a.len() == b.len());
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            if i < a.len() - 1 {
                assert(a.drop_last()[i] == b.drop_last()[i]);
            }
        }
        assert(a =~= b);
    }
}


// ---------------------------------------------------------------
// State view (pre-audit section 1)
// ---------------------------------------------------------------

/// PreCandidate is outside the gate (`pre_vote` is off); `role_inv` pins
/// it away, the view's reading of it is immaterial.
pub open spec fn role_view(s: StateRole) -> LServerRole {
    match s {
        StateRole::Follower => LServerRole::Follower,
        StateRole::Candidate => LServerRole::Candidate,
        StateRole::Leader => LServerRole::Leader,
        // [A7] a pre-candidate has changed no modeled state: it reads as a Follower
        StateRole::PreCandidate => LServerRole::Follower,
    }
}

/// The spec's `LSendAppendEntries` label for a wire append or heartbeat;
/// [A10] `LSendSnapshot`'s for a snapshot.
pub open spec fn send_label(voters: Set<u64>, m: Message) -> ActionLabel {
    if m.msg_type == MessageType::MsgSnapshot {
        ActionLabel::SendSnapshot {
            follower: rank(voters, m.to),
            snap_index: if m.snapshot is Some { m.snapshot.unwrap().spec_metadata().index as int } else { 0int },
        }
    } else {
    ActionLabel::SendAppendEntries {
        follower: rank(voters, m.to),
        entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
        entry_value: if m.entries@.len() > 0 { entry_value(m.entries@[0]) } else { 0int },
        entry_change: if m.entries@.len() > 0 { entry_change(voters, m.entries@[0]) } else { LConfChange::NoChange },
        prev_log_index: m.index as int,
        prev_log_term: m.log_term as int,
        has_entry: m.entries@.len() > 0,
        leader_commit: m.commit as int,
        read_ctx: if m.msg_type == MessageType::MsgHeartbeat && m.context@.len() > 0 { ctx_view(m.context@) } else { 0int },
    }
    }
}

/// [A7-5 BR1] How many semantic messages a wire message bundles: an append
/// carrying k > 1 entries is k AppendEntries (one per entry, the spec's single
/// payload); a vote request or answer is the vote plus the CommitInfo it
/// carries; a granted pre-vote answer is nothing; everything else is one.
pub open spec fn msg_view_count(m: Message) -> int {
    if m.msg_type == MessageType::MsgAppend && m.entries@.len() > 1 {
        m.entries@.len() as int
    } else if m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestVoteResponse {
        2int
    } else if m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject {
        0int
    } else {
        1int
    }
}

/// [A7-5 BR1] The i-th semantic message of a wire message (component 0 is
/// `msg_view`): component i of an append carries entry i at prev
/// `index + i`, whose term is entry i-1's; same term, leader and commit.
pub open spec fn msg_view_at(voters: Set<u64>, m: Message, i: int) -> LRaftMessage {
    if m.msg_type == MessageType::MsgAppend && 0 < i < m.entries@.len() {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: m.index + i,
            prev_term: m.entries@[i - 1].term as int,
            entry_term: m.entries@[i].term as int,
            value: entry_value(m.entries@[i]),
            entry_change: entry_change(voters, m.entries@[i]),
            has_entry: true,
            leader_commit: m.commit as int,
            read_ctx: 0int,
        }
    } else if (m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestVoteResponse) && i == 1 {
        // the commit position a vote request or answer carries
        ci_view(m)
    } else {
        msg_view(voters, m)
    }
}

/// [A7-5 BR1] The spec's `LSendAppendEntries` label for component i.
pub open spec fn send_label_at(voters: Set<u64>, m: Message, i: int) -> ActionLabel {
    if m.msg_type == MessageType::MsgAppend && 0 < i < m.entries@.len() {
        ActionLabel::SendAppendEntries {
            follower: rank(voters, m.to),
            entry_term: m.entries@[i].term as int,
            entry_value: entry_value(m.entries@[i]),
            entry_change: entry_change(voters, m.entries@[i]),
            prev_log_index: m.index + i,
            prev_log_term: m.entries@[i - 1].term as int,
            has_entry: true,
            leader_commit: m.commit as int,
            read_ctx: 0int,
        }
    } else {
        send_label(voters, m)
    }
}

// ---------------------------------------------------------------
// [A14 T1] The send rule, instantiated: raft-rs's messages as the core's wire
// messages (`protocol::ghost_log_wire`). A wire message stands for `msg_view_count`
// spec messages, component i reads as `msg_view_at`, it goes to the rank of `m.to`,
// and a vote request's recorded destination is free (one semantic send, a copy to
// every node). The names below are the port's since A7-5; each forwards to the core.
// ---------------------------------------------------------------

/// Raft's wire view.
pub struct RaftWire { pub voters: Set<u64> }

impl crate::protocol::ghost_log_wire::WireView<crate::protocol::Raft::ghost_log::RaftP> for RaftWire {
    type Wire = Message;
    open spec fn count(&self, m: Message) -> int { msg_view_count(m) }
    open spec fn view_at(&self, m: Message, i: int) -> LRaftMessage { msg_view_at(self.voters, m, i) }
    open spec fn dst(&self, m: Message) -> int { rank(self.voters, m.to) }
    open spec fn free_dst(&self, m: Message) -> bool {
        m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote
    }
    open spec fn label_at(&self, m: Message, i: int) -> ActionLabel { send_label_at(self.voters, m, i) }
    open spec fn modeled(&self, m: Message) -> bool { modeled_msg_type(m.msg_type) }
    open spec fn from(&self, m: Message) -> u64 { m.from }
    proof fn lemma_count_nonneg(&self, m: Message) {}
}

pub open spec fn raft_wire(voters: Set<u64>) -> RaftWire { RaftWire { voters } }

/// [A7-5 BR1] Component i of `m` has a `Send` in `l` (E1 per component); a
/// broadcast's recorded destination is free, anything else goes to `m.to`.
/// (Stated in Raft's terms, so the port's proofs show it from a witness as they
/// always have; `lemma_comp_recorded_iff` is its reading as the core's.)
pub open spec fn comp_recorded_in(l: Seq<GEntry>, voters: Set<u64>, m: Message, i: int) -> bool {
    exists|k: int, d: int| 0 <= k < l.len()
        && l[k] == GEntry::Send(d, msg_view_at(voters, m, i))
        && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(voters, m.to))
}

pub proof fn lemma_comp_recorded_iff(l: Seq<GEntry>, voters: Set<u64>, m: Message, i: int)
    ensures comp_recorded_in(l, voters, m, i) == crate::protocol::ghost_log_wire::comp_recorded::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), m, i),
{
    let w = raft_wire(voters);
    if comp_recorded_in(l, voters, m, i) {
        let (k, d) = choose|k: int, d: int| 0 <= k < l.len()
            && l[k] == GEntry::Send(d, msg_view_at(voters, m, i))
            && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(voters, m.to));
        assert(l[k] == GEntry::Send(d, w.view_at(m, i)) && (w.free_dst(m) || d == w.dst(m)));
    }
    if crate::protocol::ghost_log_wire::comp_recorded::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, w, m, i) {
        let (k, d) = choose|k: int, d: int| 0 <= k < l.len()
            && l[k] == GEntry::Send(d, w.view_at(m, i))
            && (w.free_dst(m) || d == w.dst(m));
        assert(l[k] == GEntry::Send(d, msg_view_at(voters, m, i)));
    }
}

/// [A7-5 BR1] Components `0..n` of `m` are all recorded in `l` (recursive on
/// purpose: no quantifier, so it transfers between equal logs by congruence).
pub open spec fn comps_recorded_in(l: Seq<GEntry>, voters: Set<u64>, m: Message, n: int) -> bool
    decreases n,
{
    n <= 0 || (comp_recorded_in(l, voters, m, n - 1) && comps_recorded_in(l, voters, m, n - 1))
}

/// [A14 T1] The two predicates read as the core's (`protocol::ghost_log_wire`): the
/// bridge through which the port uses the core's lemmas.
pub proof fn lemma_comps_recorded_iff(l: Seq<GEntry>, voters: Set<u64>, m: Message, n: int)
    ensures comps_recorded_in(l, voters, m, n) == crate::protocol::ghost_log_wire::comps_recorded::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), m, n),
    decreases n,
{
    if n > 0 {
        lemma_comp_recorded_iff(l, voters, m, n - 1);
        lemma_comps_recorded_iff(l, voters, m, n - 1);
    }
}

/// [A14 T1] The port's send rule on a queue (`Raft::wire_ok`, in its own terms) read as the core's.
pub proof fn lemma_wire_ok_iff(l: Seq<GEntry>, voters: Set<u64>, msgs: Seq<Message>, me: u64)
    ensures
        (forall|i: int| 0 <= i < msgs.len() ==> (modeled_msg_type((#[trigger] msgs[i]).msg_type) ==> (msgs[i].from == me && comps_recorded_in(l, voters, msgs[i], msg_view_count(msgs[i])))))
            == crate::protocol::ghost_log_wire::wire_ok::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), msgs, me),
{
    let w = raft_wire(voters);
    assert forall|i: int| 0 <= i < msgs.len() implies
        (modeled_msg_type((#[trigger] msgs[i]).msg_type) ==> (msgs[i].from == me && comps_recorded_in(l, voters, msgs[i], msg_view_count(msgs[i]))))
        == crate::protocol::ghost_log_wire::wire_msg_ok::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, w, msgs[i], me) by {
        lemma_comps_recorded_iff(l, voters, msgs[i], msg_view_count(msgs[i]));
    }
}

pub proof fn lemma_comps_recorded_at(l: Seq<GEntry>, voters: Set<u64>, m: Message, n: int, j: int)
    requires comps_recorded_in(l, voters, m, n), 0 <= j < n,
    ensures comp_recorded_in(l, voters, m, j),
{
    lemma_comps_recorded_iff(l, voters, m, n);
    crate::protocol::ghost_log_wire::lemma_comps_recorded_at::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), m, n, j);
    lemma_comp_recorded_iff(l, voters, m, j);
}

pub proof fn lemma_comps_recorded_of_forall(l: Seq<GEntry>, voters: Set<u64>, m: Message, n: int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] comp_recorded_in(l, voters, m, j),
    ensures comps_recorded_in(l, voters, m, n),
{
    assert forall|j: int| 0 <= j < n implies #[trigger] crate::protocol::ghost_log_wire::comp_recorded::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), m, j) by {
        assert(comp_recorded_in(l, voters, m, j));
        lemma_comp_recorded_iff(l, voters, m, j);
    }
    crate::protocol::ghost_log_wire::lemma_comps_recorded_of_forall::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, raft_wire(voters), m, n);
    lemma_comps_recorded_iff(l, voters, m, n);
}

pub proof fn lemma_comps_recorded_prefix(l: Seq<GEntry>, l2: Seq<GEntry>, voters: Set<u64>, m: Message, n: int)
    requires l2.len() >= l.len(), l2.take(l.len() as int) == l, comps_recorded_in(l, voters, m, n),
    ensures comps_recorded_in(l2, voters, m, n),
{
    lemma_comps_recorded_iff(l, voters, m, n);
    crate::protocol::ghost_log_wire::lemma_comps_recorded_prefix::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, l2, raft_wire(voters), m, n);
    lemma_comps_recorded_iff(l2, voters, m, n);
}

/// Dropping a trailing opener loses no Send.
pub proof fn lemma_comps_recorded_drop_opener(short: Seq<GEntry>, long: Seq<GEntry>, voters: Set<u64>, m: Message, n: int)
    requires
        long.len() == short.len() + 1, long.take(short.len() as int) == short, is_opener(long.last()),
        comps_recorded_in(long, voters, m, n),
    ensures comps_recorded_in(short, voters, m, n),
{
    lemma_comps_recorded_iff(long, voters, m, n);
    crate::protocol::ghost_log_wire::lemma_comps_recorded_drop_opener::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(short, long, raft_wire(voters), m, n);
    lemma_comps_recorded_iff(short, voters, m, n);
}

/// A component recorded in a prefix is recorded in the whole.
pub proof fn lemma_comp_recorded_prefix(l: Seq<GEntry>, l2: Seq<GEntry>, voters: Set<u64>, m: Message, i: int)
    requires l2.len() >= l.len(), l2.take(l.len() as int) == l, comp_recorded_in(l, voters, m, i),
    ensures comp_recorded_in(l2, voters, m, i),
{
    lemma_comp_recorded_iff(l, voters, m, i);
    crate::protocol::ghost_log_wire::lemma_comp_recorded_prefix::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, l2, raft_wire(voters), m, i);
    lemma_comp_recorded_iff(l2, voters, m, i);
}

/// [A7-5 BR1] The ghost log after emitting components `0..i` of one leader
/// send: one (Tick, Send, Close) triple per component, in order.
pub open spec fn emit_msg(voters: Set<u64>, log: Seq<GEntry>, m: Message, i: int) -> Seq<GEntry> {
    crate::protocol::ghost_log_wire::emit_msg::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(raft_wire(voters), log, m, i)
}

/// The ghost log after emitting `msgs[lo..hi]` as leader sends: every
/// component of every message, in order.
pub open spec fn emit_log(voters: Set<u64>, log: Seq<GEntry>, msgs: Seq<Message>, lo: int, hi: int) -> Seq<GEntry> {
    crate::protocol::ghost_log_wire::emit_log::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(raft_wire(voters), log, msgs, lo, hi)
}

/// [A14 H2] An emission adds no `Ready` mark (its entries are ticks, sends and closes).
pub proof fn lemma_emit_msg_no_marks(voters: Set<u64>, log: Seq<GEntry>, m: Message, i: int)
    requires i >= 0,
    ensures ({
        let e = emit_msg(voters, log, m, i);
        e.len() >= log.len() && e.take(log.len() as int) == log
            && forall|t: int| log.len() <= t < e.len() ==> !crate::ports::raftrs::certs::is_ready_mark(#[trigger] e[t])
    }),
{
    crate::protocol::ghost_log_wire::lemma_emit_msg_no_marks::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(raft_wire(voters), log, m, i);
}

pub proof fn lemma_emit_log_no_marks(voters: Set<u64>, log: Seq<GEntry>, msgs: Seq<Message>, lo: int, hi: int)
    requires 0 <= lo <= hi <= msgs.len(),
    ensures ({
        let e = emit_log(voters, log, msgs, lo, hi);
        e.len() >= log.len() && e.take(log.len() as int) == log
            && forall|t: int| log.len() <= t < e.len() ==> !crate::ports::raftrs::certs::is_ready_mark(#[trigger] e[t])
    }),
{
    crate::protocol::ghost_log_wire::lemma_emit_log_no_marks::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(raft_wire(voters), log, msgs, lo, hi);
}

/// `RaftLog::maybe_append`'s accept case, as a predicate on the conflict
/// position it found (its functional contract, restated for the lemma above).
pub open spec fn append_conflict<T: Storage>(rl0: crate::ports::raftrs::raft_log::RaftLog<T>,
    rl: crate::ports::raftrs::raft_log::RaftLog<T>, m: Message, conflict: int) -> bool {
    let ents = m.entries@;
    let idx = m.index as int;
    let lni = idx + ents.len();
    &&& conflict == 0 ==> {
        &&& forall|b: Seq<LLogEntry>| #[trigger] rl.log_view_over(b) == rl0.log_view_over(b)
        &&& forall|k: int| 0 <= k < ents.len() ==>
                rl0.spec_match_term((#[trigger] ents[k]).index as int, ents[k].term as int)
    }
    &&& conflict != 0 ==> {
        &&& idx + 1 <= conflict <= lni
        &&& conflict > rl0.committed
        &&& forall|k: int| 0 <= k < conflict - idx - 1 ==>
                rl0.spec_match_term((#[trigger] ents[k]).index as int, ents[k].term as int)
        &&& !rl0.spec_match_term(conflict, ents[conflict - idx - 1].term as int)
        &&& rl.spec_last_index() == lni
        &&& forall|b: Seq<LLogEntry>| #[trigger] rl.log_view_over(b) == rl0.log_view_over(b).take(conflict - 1) + ents_view(rl.universe@, ents.skip(conflict - idx - 1))
    }
}

// ---------------------------------------------------------------
// [A7-5 BR2] Ghost decomposition of a multi-entry append: one spec step per
// entry, all replayed from the single exec write.
// ---------------------------------------------------------------

/// The follower's state after accepting components `0..i` of an append,
/// each one LFollowerAppendEntries's effect at the follower's own term.
pub open spec fn append_state(s0: LState, voters: Set<u64>, m: Message, i: int) -> LState
    decreases i,
{
    if i <= 0 {
        s0
    } else {
        let s = append_state(s0, voters, m, i - 1);
        let v = msg_view_at(voters, m, i - 1);
        LState {
            log: ae_log_after(s, v->AppendEntries_prev_index, v->AppendEntries_entry_term, v->AppendEntries_value, v->AppendEntries_entry_change, v->AppendEntries_has_entry),
            commit_index: ae_commit_after(s, v->AppendEntries_leader_commit, v->AppendEntries_prev_index + ae_entry_count(v->AppendEntries_has_entry)),
            pending_reads: Seq::<LReadReq>::empty(), // [A8] a follower's read state is empty (role_inv)
            served_ctxs: Set::<int>::empty(),
            ..s
        }
    }
}

/// [A8] The read state stays empty along the decomposition (it starts
/// empty at a follower, and every component clears it).
pub proof fn lemma_append_state_reads_empty(s0: LState, voters: Set<u64>, m: Message, i: int)
    requires
        s0.pending_reads == Seq::<LReadReq>::empty(), s0.served_ctxs == Set::<int>::empty(),
    ensures
        append_state(s0, voters, m, i).pending_reads == Seq::<LReadReq>::empty(),
        append_state(s0, voters, m, i).served_ctxs == Set::<int>::empty(),
    decreases i,
{
    if i > 0 { lemma_append_state_reads_empty(s0, voters, m, i - 1); }
}

/// The response component `j` of an accepted append sends: success at
/// match `index + j + 1`. Only the last one has a wire copy.
pub open spec fn append_resp(my_id: int, m: Message, j: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: m.term as int, success: true, match_index: m.index + j + 1, follower: my_id, read_ctx: 0int }
}

/// The label component `j` closes with (its fields are the component's).
pub open spec fn append_label(voters: Set<u64>, m: Message, j: int) -> ActionLabel {
    let v = msg_view_at(voters, m, j);
    ActionLabel::FollowerAppendEntries {
        ae_term: v->AppendEntries_term, ae_leader: v->AppendEntries_leader,
        ae_prev_index: v->AppendEntries_prev_index, ae_prev_term: v->AppendEntries_prev_term,
        ae_entry_term: v->AppendEntries_entry_term, ae_value: v->AppendEntries_value,
        ae_change: v->AppendEntries_entry_change,
        ae_has_entry: v->AppendEntries_has_entry, ae_leader_commit: v->AppendEntries_leader_commit,
    }
}

/// What one component's step needs of the state it starts from.
pub open spec fn comp_step_ok(s: LState, v: LRaftMessage) -> bool {
    &&& v is AppendEntries
    &&& v->AppendEntries_term == s.current_term
    &&& s.role is Follower
    &&& v->AppendEntries_prev_index >= 0
    &&& prev_log_ok(s, v->AppendEntries_prev_index, v->AppendEntries_prev_term)
    &&& truncate_ok(s, v->AppendEntries_prev_index, v->AppendEntries_entry_term, v->AppendEntries_has_entry)
}

/// The log after components `0..i`, read off `maybe_append`'s conflict
/// position: untouched below the conflict, the matching prefix plus the
/// entries from the conflict on afterwards.
pub open spec fn partial_log(voters: Set<u64>, lv0: Seq<LLogEntry>, m: Message, conflict: int, i: int) -> Seq<LLogEntry> {
    if conflict == 0 || m.index + i < conflict {
        lv0
    } else {
        lv0.take(conflict - 1) + ents_view(voters, m.entries@.subrange(conflict - m.index - 1, i))
    }
}

/// One component's step closes LFollowerAppendEntries between its states.
pub proof fn lemma_comp_action(s0: LState, voters: Set<u64>, my_id: int, c: LConstants, m: Message, j: int)
    requires
        c.my_id == my_id,
        j >= 0,
        m.msg_type == MessageType::MsgAppend, m.entries@.len() >= 1, 0 <= j < m.entries@.len(),
        comp_step_ok(append_state(s0, voters, m, j), msg_view_at(voters, m, j)),
    ensures
        action_holds(append_label(voters, m, j), append_state(s0, voters, m, j), append_state(s0, voters, m, j + 1), c, seq![append_resp(my_id, m, j)]),
{
    let s = append_state(s0, voters, m, j);
    let s_ = append_state(s0, voters, m, j + 1);
    let v = msg_view_at(voters, m, j);
    let term = v->AppendEntries_term;
    assert(step_down_if_needed(s, term) == s);
    assert(v->AppendEntries_prev_index == m.index + j);
    assert(v->AppendEntries_has_entry);
    assert(v->AppendEntries_term == m.term as int);
    assert(s_ == (LState {
        current_term: term,
        role: LServerRole::Follower,
        has_voted: s.has_voted,
        voted_for: s.voted_for,
        votes_granted: s.votes_granted,
        log: ae_log_after(s, v->AppendEntries_prev_index, v->AppendEntries_entry_term, v->AppendEntries_value, v->AppendEntries_entry_change, v->AppendEntries_has_entry),
        commit_index: ae_commit_after(s, v->AppendEntries_leader_commit, v->AppendEntries_prev_index + ae_entry_count(v->AppendEntries_has_entry)),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        ..s
    }));
    assert(seq![append_resp(my_id, m, j)] =~= seq![LRaftMessage::AppendResponse {
        term: term, success: true,
        match_index: v->AppendEntries_prev_index + ae_entry_count(v->AppendEntries_has_entry),
        follower: c.my_id,
        read_ctx: 0int,
    }]);
}

/// A map over a pushed sequence pushes the mapped element.
pub proof fn lemma_ents_view_push(voters: Set<u64>, s: Seq<crate::ports::raftrs::eraftpb::Entry>, e: crate::ports::raftrs::eraftpb::Entry)
    ensures ents_view(voters, s.push(e)) =~= ents_view(voters, s).push(entry_view(voters, e)),
{
}

/// [A7-5 BR2] The decomposition's ingredients, packed once: the entries
/// below the conflict match the follower's log position by position.
pub proof fn lemma_matched_entries<T: Storage>(rl0: crate::ports::raftrs::raft_log::RaftLog<T>, rl: crate::ports::raftrs::raft_log::RaftLog<T>, m: Message, conflict: int, base: Seq<LLogEntry>)
    requires
        rl0.wf(), rl0.spec_last_index() >= 0,
        m.msg_type == MessageType::MsgAppend,
        crate::ports::raftrs::raft::append_msg_wf(m),
        m.index >= rl0.committed, // [A14 H3] the matched positions sit above the commit index: the node holds their terms
        append_conflict(rl0, rl, m, conflict),
    ensures
        forall|j: int| 0 <= j < m.entries@.len() && (conflict == 0 || j < conflict - m.index - 1) ==>
            1 <= m.index + 1 + j <= rl0.spec_last_index()
            && rl0.log_view_over(base)[m.index + j].term == (#[trigger] m.entries@[j]).term as int,
{
    let idx = m.index as int;
    let ents = m.entries@;
    assert forall|j: int| 0 <= j < ents.len() && (conflict == 0 || j < conflict - idx - 1) implies
        1 <= idx + 1 + j <= rl0.spec_last_index()
        && rl0.log_view_over(base)[idx + j].term == (#[trigger] ents[j]).term as int by {
        assert(ents[j].index == idx + 1 + j);
        assert(ents[j].term > 0);
        assert(rl0.spec_match_term(ents[j].index as int, ents[j].term as int));
        assert(1 <= idx + 1 + j <= rl0.spec_last_index());
        assert(rl0.spec_term_at(idx + 1 + j) == ents[j].term as int);
        assert(rl0.term_known(idx + 1 + j));
        rl0.lemma_view_term(base, idx + 1 + j);
    }
}

/// The state shape the induction carries: component j starts from the
/// partial log and the running commit.
pub open spec fn decomp_shape(voters: Set<u64>, s0: LState, lv0: Seq<LLogEntry>, m: Message, conflict: int, s: LState, j: int) -> bool {
    s == (LState {
        log: partial_log(voters, lv0, m, conflict, j),
        commit_index: if j == 0 { s0.commit_index } else { ae_commit_after(s0, m.commit as int, m.index + j) },
        // [A8] the first component clears the (already empty) read state
        pending_reads: if j == 0 { s0.pending_reads } else { Seq::<LReadReq>::empty() },
        served_ctxs: if j == 0 { s0.served_ctxs } else { Set::<int>::empty() },
        ..s0
    })
}

/// Component j's guards hold on its start state.
pub proof fn lemma_comp_guards<T: Storage>(
    s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, rl: crate::ports::raftrs::raft_log::RaftLog<T>,
    voters: Set<u64>, m: Message, conflict: int, s: LState, j: int,
)
    requires
        rl0.universe@ == voters, rl.universe@ == voters, // [A9] the log ranks in the universe
        rl0.wf(), rl0.spec_last_index() >= 0,
        s0.log == rl0.log_view_over(s0.log),
        s0.commit_index == rl0.committed as int,
        s0.current_term == m.term as int,
        s0.role is Follower,
        m.msg_type == MessageType::MsgAppend,
        crate::ports::raftrs::raft::append_msg_wf(m), m.entries@.len() >= 1,
        m.index > 0 ==> m.log_term > 0,
        m.index == 0 ==> m.log_term == 0,
        m.index >= rl0.committed,
        rl0.spec_match_term(m.index as int, m.log_term as int),
        append_conflict(rl0, rl, m, conflict),
        0 <= j < m.entries@.len(),
        decomp_shape(voters, s0, rl0.log_view_over(s0.log), m, conflict, s, j),
    ensures
        comp_step_ok(s, msg_view_at(voters, m, j)),
{
    let idx = m.index as int;
    let lv0 = rl0.log_view_over(s0.log);
    let n0 = lv0.len() as int;
    let ents = m.entries@;
    let mc = m.commit as int;
    let v = msg_view_at(voters, m, j);
    let e = ents[j];
    let prev = idx + j;
    lemma_matched_entries(rl0, rl, m, conflict, s0.log);
    assert(n0 == rl0.spec_last_index());
    assert(v is AppendEntries);
    assert(v->AppendEntries_term == m.term as int);
    assert(v->AppendEntries_prev_index == prev);
    assert(v->AppendEntries_entry_term == e.term as int);
    assert(v->AppendEntries_has_entry);
    assert(e.index == idx + 1 + j);
    assert(e.term > 0);
    let matched_before = conflict == 0 || j < conflict - idx - 1;
    if matched_before {
        assert(1 <= idx + 1 + j <= n0 && lv0[idx + j].term == e.term as int);
        assert(s.log == lv0);
    }
    // prev_log_ok
    if j == 0 {
        assert(v->AppendEntries_prev_term == m.log_term as int);
        assert(s.log == lv0);
        if idx > 0 {
            assert(m.log_term > 0);
            assert(1 <= idx <= n0);
            assert(rl0.spec_term_at(idx) == m.log_term as int);
            assert(lv0[idx - 1].term == m.log_term as int);
        }
        assert(prev_log_ok(s, prev, v->AppendEntries_prev_term));
    } else {
        assert(v->AppendEntries_prev_term == ents[j - 1].term as int);
        if conflict == 0 || j - 1 < conflict - idx - 1 {
            assert(s.log == lv0);
            assert(1 <= idx + j <= n0 && lv0[idx + j - 1].term == ents[j - 1].term as int);
        } else {
            let j0 = conflict - idx - 1;
            assert(0 <= j0 <= j - 1);
            assert(conflict - 1 <= n0) by {
                if j0 == 0 { if idx > 0 { assert(1 <= idx <= n0); } }
                else { let e0 = ents[j0 - 1]; assert(e0 == ents[j0 - 1]); assert(1 <= idx + 1 + (j0 - 1) <= n0); }
            }
            assert(s.log == lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j0, j)));
            assert(ents_view(voters, ents.subrange(j0, j)).len() == j - j0);
            assert(s.log.len() == idx + j);
            assert(s.log[idx + j - 1] == ents_view(voters, ents.subrange(j0, j))[j - 1 - j0]);
            assert(s.log[idx + j - 1] == entry_view(voters, ents.subrange(j0, j)[j - 1 - j0]));
            assert(s.log[idx + j - 1] == entry_view(voters, ents[j - 1]));
        }
        assert(prev_log_ok(s, prev, v->AppendEntries_prev_term));
    }
    // truncate_ok
    if matched_before {
        assert(prev < s.log.len() && s.log[prev].term == e.term as int);
        assert(truncate_ok(s, prev, e.term as int, true));
    } else if j == conflict - idx - 1 {
        assert(s.log == lv0);
        assert(conflict > rl0.committed);
        assert(s.commit_index <= prev) by {
            if j == 0 { assert(s.commit_index == rl0.committed as int); }
            else { assert(s.commit_index == ae_commit_after(s0, mc, idx + j)); }
        }
        assert(truncate_ok(s, prev, e.term as int, true));
    } else {
        let j0 = conflict - idx - 1;
        assert(conflict - 1 <= n0) by {
            if j0 == 0 { if idx > 0 { assert(1 <= idx <= n0); } }
            else { let e0 = ents[j0 - 1]; assert(e0 == ents[j0 - 1]); assert(1 <= idx + 1 + (j0 - 1) <= n0); }
        }
        assert(s.log.len() == idx + j);
        assert(truncate_ok(s, prev, e.term as int, true));
    }
    assert(comp_step_ok(s, v));
}

/// Component j's step lands on the next partial log and running commit.
pub proof fn lemma_comp_after<T: Storage>(
    s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, rl: crate::ports::raftrs::raft_log::RaftLog<T>,
    voters: Set<u64>, m: Message, conflict: int, s: LState, j: int,
)
    requires
        rl0.universe@ == voters, rl.universe@ == voters, // [A9] the log ranks in the universe
        rl0.wf(), rl0.spec_last_index() >= 0,
        s0.log == rl0.log_view_over(s0.log),
        s0.commit_index == rl0.committed as int,
        s0.current_term == m.term as int,
        s0.role is Follower,
        m.msg_type == MessageType::MsgAppend,
        crate::ports::raftrs::raft::append_msg_wf(m), m.entries@.len() >= 1,
        m.index > 0 ==> m.log_term > 0,
        m.index == 0 ==> m.log_term == 0,
        m.index >= rl0.committed,
        rl0.spec_match_term(m.index as int, m.log_term as int),
        append_conflict(rl0, rl, m, conflict),
        0 <= j < m.entries@.len(),
        decomp_shape(voters, s0, rl0.log_view_over(s0.log), m, conflict, s, j),
    ensures
        ({
            let v = msg_view_at(voters, m, j);
            let s1 = LState {
                log: ae_log_after(s, v->AppendEntries_prev_index, v->AppendEntries_entry_term, v->AppendEntries_value, v->AppendEntries_entry_change, v->AppendEntries_has_entry),
                commit_index: ae_commit_after(s, v->AppendEntries_leader_commit, v->AppendEntries_prev_index + ae_entry_count(v->AppendEntries_has_entry)),
                pending_reads: Seq::<LReadReq>::empty(),
                served_ctxs: Set::<int>::empty(),
                ..s
            };
            decomp_shape(voters, s0, rl0.log_view_over(s0.log), m, conflict, s1, j + 1)
        }),
{
    let idx = m.index as int;
    let lv0 = rl0.log_view_over(s0.log);
    let n0 = lv0.len() as int;
    let ents = m.entries@;
    let mc = m.commit as int;
    let v = msg_view_at(voters, m, j);
    let e = ents[j];
    let prev = idx + j;
    let i = j + 1;
    lemma_matched_entries(rl0, rl, m, conflict, s0.log);
    assert(n0 == rl0.spec_last_index());
    assert(v->AppendEntries_prev_index == prev);
    assert(v->AppendEntries_entry_term == e.term as int);
    assert(v->AppendEntries_value == entry_value(e));
    assert(v->AppendEntries_has_entry);
    assert(v->AppendEntries_leader_commit == mc);
    assert(e.index == idx + 1 + j);
    assert(e.term > 0);
    let e_view = entry_view(voters, e);
    assert(v->AppendEntries_entry_change == entry_change(voters, e));
    let log1 = ae_log_after(s, prev, e.term as int, entry_value(e), entry_change(voters, e), true);
    let matched_before = conflict == 0 || j < conflict - idx - 1;
    if matched_before {
        assert(1 <= idx + 1 + j <= n0 && lv0[idx + j].term == e.term as int);
        assert(s.log == lv0);
        assert(log1 == lv0);
        assert(partial_log(voters, lv0, m, conflict, i) == lv0);
    } else if j == conflict - idx - 1 {
        assert(s.log == lv0);
        assert(prev <= n0) by {
            if j == 0 { if idx > 0 { assert(1 <= idx <= n0); } }
            else { assert(1 <= idx + 1 + (j - 1) <= n0); }
        }
        assert(!rl0.spec_match_term(conflict, e.term as int));
        if prev == n0 {
            assert(log1 == lv0.push(e_view));
            assert(lv0.take(conflict - 1) =~= lv0);
        } else {
            assert(prev < n0);
            assert(1 <= conflict <= n0);
            assert(rl0.spec_term_at(conflict) != e.term as int);
            assert(lv0[prev].term != e.term as int);
            assert(log1 == lv0.take(prev).push(e_view));
        }
        assert(ents.subrange(j, i) =~= seq![e]);
        assert(ents_view(voters, ents.subrange(j, i)) =~= seq![e_view]);
        assert(log1 =~= lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j, i)));
        assert(partial_log(voters, lv0, m, conflict, i) == lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j, i)));
    } else {
        let j0 = conflict - idx - 1;
        assert(conflict - 1 <= n0) by {
            if j0 == 0 { if idx > 0 { assert(1 <= idx <= n0); } }
            else { let e0 = ents[j0 - 1]; assert(e0 == ents[j0 - 1]); assert(1 <= idx + 1 + (j0 - 1) <= n0); }
        }
        assert(s.log == lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j0, j)));
        assert(ents_view(voters, ents.subrange(j0, j)).len() == j - j0);
        assert(s.log.len() == idx + j);
        assert(log1 == s.log.push(e_view));
        assert(ents.subrange(j0, i) =~= ents.subrange(j0, j).push(e));
        lemma_ents_view_push(voters, ents.subrange(j0, j), e);
        assert(log1 =~= lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j0, i)));
        assert(partial_log(voters, lv0, m, conflict, i) == lv0.take(conflict - 1) + ents_view(voters, ents.subrange(j0, i)));
    }
    // the commit after
    let ci1 = ae_commit_after(s, mc, prev + 1);
    if j == 0 {
        assert(s.commit_index == s0.commit_index);
    } else {
        assert(s.commit_index == ae_commit_after(s0, mc, idx + j));
    }
    assert(ci1 == ae_commit_after(s0, mc, idx + i));
}

/// [A7-5 BR2] The decomposition: the k components accepted one after the
/// other, each satisfying LFollowerAppendEntries's guards, arrive at the log
/// and commit `maybe_append` produced in one write.
pub proof fn lemma_append_decomposition<T: Storage>(
    s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, rl: crate::ports::raftrs::raft_log::RaftLog<T>,
    voters: Set<u64>, m: Message, conflict: int, i: int,
)
    requires
        rl0.universe@ == voters, rl.universe@ == voters, // [A9] the log ranks in the universe
        rl0.wf(), rl0.spec_last_index() >= 0,
        s0.log == rl0.log_view_over(s0.log),
        s0.commit_index == rl0.committed as int,
        s0.current_term == m.term as int,
        s0.role is Follower,
        m.msg_type == MessageType::MsgAppend,
        crate::ports::raftrs::raft::append_msg_wf(m), m.entries@.len() >= 1,
        m.index > 0 ==> m.log_term > 0,
        m.index == 0 ==> m.log_term == 0,
        m.index >= rl0.committed,
        rl0.spec_match_term(m.index as int, m.log_term as int),
        append_conflict(rl0, rl, m, conflict),
        0 <= i <= m.entries@.len(),
    ensures
        forall|j: int| 0 <= j < i ==> #[trigger] comp_step_ok(append_state(s0, voters, m, j), msg_view_at(voters, m, j)),
        decomp_shape(voters, s0, rl0.log_view_over(s0.log), m, conflict, append_state(s0, voters, m, i), i),
    decreases i,
{
    if i > 0 {
        lemma_append_decomposition(s0, rl0, rl, voters, m, conflict, i - 1);
        let j = i - 1;
        let s = append_state(s0, voters, m, j);
        lemma_comp_guards(s0, rl0, rl, voters, m, conflict, s, j);
        lemma_comp_after(s0, rl0, rl, voters, m, conflict, s, j);
        assert forall|jj: int| 0 <= jj < i implies #[trigger] comp_step_ok(append_state(s0, voters, m, jj), msg_view_at(voters, m, jj)) by {}
    } else {
        assert(partial_log(voters, rl0.log_view_over(s0.log), m, conflict, 0) == rl0.log_view_over(s0.log)) by {
            if conflict != 0 { assert(m.index + 0 < conflict); }
        }
    }
}

/// The last component's log and commit are `maybe_append`'s.
pub proof fn lemma_append_decomposition_final<T: Storage>(
    s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, rl: crate::ports::raftrs::raft_log::RaftLog<T>,
    voters: Set<u64>, m: Message, conflict: int,
)
    requires
        rl0.universe@ == voters, rl.universe@ == voters, // [A9] the log ranks in the universe
        rl0.wf(), rl0.spec_last_index() >= 0,
        s0.log == rl0.log_view_over(s0.log),
        s0.commit_index == rl0.committed as int,
        s0.current_term == m.term as int,
        s0.role is Follower,
        m.msg_type == MessageType::MsgAppend,
        crate::ports::raftrs::raft::append_msg_wf(m), m.entries@.len() >= 1,
        m.index > 0 ==> m.log_term > 0,
        m.index == 0 ==> m.log_term == 0,
        m.index >= rl0.committed,
        rl0.spec_match_term(m.index as int, m.log_term as int),
        append_conflict(rl0, rl, m, conflict),
        s0.pending_reads == Seq::<LReadReq>::empty(), s0.served_ctxs == Set::<int>::empty(), // [A8]
        rl.committed as int == ({
            let lni = m.index + m.entries@.len();
            let to_commit = if m.commit < lni { m.commit as int } else { lni };
            if to_commit > rl0.committed { to_commit } else { rl0.committed as int }
        }),
    ensures
        forall|j: int| 0 <= j < m.entries@.len() ==> #[trigger] comp_step_ok(append_state(s0, voters, m, j), msg_view_at(voters, m, j)),
        append_state(s0, voters, m, m.entries@.len() as int) == (LState { log: rl.log_view_over(s0.log), commit_index: rl.committed as int, ..s0 }),
{
    let k = m.entries@.len() as int;
    lemma_append_decomposition(s0, rl0, rl, voters, m, conflict, k);
    let lv0 = rl0.log_view_over(s0.log);
    let idx = m.index as int;
    let sk = append_state(s0, voters, m, k);
    assert(sk == (LState {
        log: partial_log(voters, lv0, m, conflict, k),
        commit_index: ae_commit_after(s0, m.commit as int, idx + k),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        ..s0
    }));
    if conflict == 0 {
        assert(partial_log(voters, lv0, m, conflict, k) == lv0);
        assert(rl.log_view_over(s0.log) == lv0);
    } else {
        let j0 = conflict - idx - 1;
        assert(idx + k >= conflict);
        assert(m.entries@.subrange(j0, k) =~= m.entries@.skip(j0));
        assert(partial_log(voters, lv0, m, conflict, k) == lv0.take(conflict - 1) + ents_view(voters, m.entries@.subrange(j0, k)));
        assert(rl.log_view_over(s0.log) == lv0.take(conflict - 1) + ents_view(voters, m.entries@.skip(j0)));
    }
    assert(ae_commit_after(s0, m.commit as int, idx + k) == rl.committed as int);
}

/// [A7-5 BR2] The ghost log after the follower's groups for components
/// `0..i` (`l` ends in the group opener of component 0): each group records
/// the two writes, the response and the close; components 1.. open their own
/// Recv of the same wire message.
pub open spec fn append_groups(voters: Set<u64>, my_id: int, src: int, l: Seq<GEntry>, s0: LState, m: Message, i: int) -> Seq<GEntry>
    decreases i,
{
    if i <= 0 {
        l
    } else {
        let g = append_groups(voters, my_id, src, l, s0, m, i - 1);
        let j = i - 1;
        let s = append_state(s0, voters, m, i);
        let g1 = if j >= 1 { g.push(GEntry::Recv(src, msg_view_at(voters, m, j))) } else { g };
        g1.push(GEntry::Set(LogField::RaftLog, LogValue::VLog(s.log)))
          .push(GEntry::Set(LogField::CommitIndex, LogValue::VInt(s.commit_index)))
          .push(GEntry::Send(src, append_resp(my_id, m, j)))
          .push(GEntry::Close(append_label(voters, m, j)))
    }
}

/// [A14 H2] The accept rewrite adds no `Ready` mark.
pub proof fn lemma_append_groups_no_marks(voters: Set<u64>, my_id: int, src: int, l: Seq<GEntry>, s0: LState, m: Message, i: int)
    requires i >= 0,
    ensures ({
        let e = append_groups(voters, my_id, src, l, s0, m, i);
        e.len() >= l.len() && e.take(l.len() as int) == l
            && forall|t: int| l.len() <= t < e.len() ==> !crate::ports::raftrs::certs::is_ready_mark(#[trigger] e[t])
    }),
    decreases i,
{
    if i > 0 {
        lemma_append_groups_no_marks(voters, my_id, src, l, s0, m, i - 1);
        let g = append_groups(voters, my_id, src, l, s0, m, i - 1);
        let e = append_groups(voters, my_id, src, l, s0, m, i);
        assert(e.take(l.len() as int) =~= g.take(l.len() as int));
        assert forall|t: int| l.len() <= t < e.len() implies !crate::ports::raftrs::certs::is_ready_mark(#[trigger] e[t]) by {
            if t < g.len() { assert(e[t] == g[t]); }
        }
    } else {
        assert(l.take(l.len() as int) =~= l);
    }
}

/// The induction behind `append_groups`.
#[verifier::rlimit(30)]
pub proof fn lemma_append_groups(voters: Set<u64>, my_id: int, src: int, l: Seq<GEntry>, s0: LState, m: Message, i: int, c: LConstants)
    requires
        log_inv(l, c), log_wf(l), routed(l),
        replay(l) == s0, seg_state(l) == s0,
        seg_sends(l) == Seq::<LRaftMessage>::empty(),
        seg_trigger(l) == Option::Some(GEntry::Recv(src, msg_view_at(voters, m, 0))),
        s0.pending_reads == Seq::<LReadReq>::empty(), s0.served_ctxs == Set::<int>::empty(), // [A8]
        c.my_id == my_id,
        m.msg_type == MessageType::MsgAppend, m.entries@.len() >= 1,
        1 <= i <= m.entries@.len(),
        forall|j: int| 0 <= j < i ==> #[trigger] comp_step_ok(append_state(s0, voters, m, j), msg_view_at(voters, m, j)),
    ensures
        log_inv(append_groups(voters, my_id, src, l, s0, m, i), c),
        log_wf(append_groups(voters, my_id, src, l, s0, m, i)),
        routed(append_groups(voters, my_id, src, l, s0, m, i)),
        fully_closed(append_groups(voters, my_id, src, l, s0, m, i)),
        replay(append_groups(voters, my_id, src, l, s0, m, i)) == append_state(s0, voters, m, i),
        append_groups(voters, my_id, src, l, s0, m, i).len() >= l.len(),
        append_groups(voters, my_id, src, l, s0, m, i).take(l.len() as int) == l,
        exists|t: int| 0 <= t < append_groups(voters, my_id, src, l, s0, m, i).len()
            && append_groups(voters, my_id, src, l, s0, m, i)[t] == GEntry::Send(src, append_resp(my_id, m, i - 1)),
    decreases i,
{
    let j = i - 1;
    let s_prev = append_state(s0, voters, m, j);
    let s = append_state(s0, voters, m, i);
    let v = msg_view_at(voters, m, j);
    let lbl = append_label(voters, m, j);
    let resp = append_resp(my_id, m, j);
    // g1: the group of component j is open with trigger Recv(src, v) and start state s_prev
    let g1: Seq<GEntry> = if j >= 1 {
        lemma_append_groups(voters, my_id, src, l, s0, m, j, c);
        let g = append_groups(voters, my_id, src, l, s0, m, j);
        lemma_seg_open(g, GEntry::Recv(src, v), c);
        lemma_routed_push_non_close(g, GEntry::Recv(src, v));
        g.push(GEntry::Recv(src, v))
    } else {
        assert(append_groups(voters, my_id, src, l, s0, m, 0) == l);
        l
    };
    assert(log_inv(g1, c) && log_wf(g1) && routed(g1));
    assert(replay(g1) == s_prev);
    assert(seg_state(g1) == s_prev);
    assert(seg_sends(g1) == Seq::<LRaftMessage>::empty());
    assert(seg_trigger(g1) == Option::Some(GEntry::Recv(src, v)));
    assert(g1.len() >= l.len() && g1.take(l.len() as int) == l) by {
        if j >= 1 {
            let g = append_groups(voters, my_id, src, l, s0, m, j);
            assert(g1.take(g.len() as int) =~= g);
            assert(g1.take(l.len() as int) =~= g1.take(g.len() as int).take(l.len() as int));
        } else {
            assert(l.take(l.len() as int) =~= l);
        }
    }
    let e_log = GEntry::Set(LogField::RaftLog, LogValue::VLog(s.log));
    let e_ci = GEntry::Set(LogField::CommitIndex, LogValue::VInt(s.commit_index));
    let g2 = g1.push(e_log);
    lemma_seg_set(g1, LogField::RaftLog, LogValue::VLog(s.log), c);
    lemma_routed_push_non_close(g1, e_log);
    let g3 = g2.push(e_ci);
    lemma_seg_set(g2, LogField::CommitIndex, LogValue::VInt(s.commit_index), c);
    lemma_routed_push_non_close(g2, e_ci);
    assert(replay(g3) == s) by {
        lemma_append_state_reads_empty(s0, voters, m, j);
        assert(replay(g2) == (LState { log: s.log, ..s_prev }));
        assert(replay(g3) == (LState { commit_index: s.commit_index, log: s.log, ..s_prev }));
        assert(s == (LState { commit_index: s.commit_index, log: s.log, ..s_prev }));
    }
    let g4 = g3.push(GEntry::Send(src, resp));
    lemma_seg_send(g3, src, resp, c);
    lemma_routed_push_non_close(g3, GEntry::Send(src, resp));
    assert(seg_sends(g4) =~= seq![resp]);
    lemma_comp_action(s0, voters, my_id, c, m, j);
    assert(action_holds(lbl, seg_state(g4), replay(g4), c, seg_sends(g4)));
    assert(label_compatible(lbl, seg_trigger(g4)));
    // the one send of the group goes back to the sender
    assert(seg_dsts_ok(g4, lbl)) by {
        assert(g4.drop_last() =~= g3);
        assert(g3.drop_last() =~= g2);
        assert(g2.drop_last() =~= g1);
        assert(last_boundary(g4) == last_boundary(g1));
        assert forall|t: int| last_boundary(g4) <= t < g4.len() && (#[trigger] g4[t]) is Send implies
            dst_ok(lbl, group_trigger(g4, g4.len() as int), g4[t]->Send_0) by {
            if t < g1.len() {
                assert(g4[t] == g1[t]);
                lemma_no_send_entries(g1, last_boundary(g1), g1.len() as int);
                assert(false);
            } else if t == g1.len() { assert(g4[t] == e_log); }
            else if t == g1.len() + 1 { assert(g4[t] == e_ci); }
            else { assert(t == g1.len() + 2); assert(g4[t]->Send_0 == src); }
        }
    }
    lemma_seg_close(g4, lbl, c);
    lemma_routed_push_close(g4, lbl);
    let g5 = g4.push(GEntry::Close(lbl));
    assert(g5 == append_groups(voters, my_id, src, l, s0, m, i));
    assert(g5.take(l.len() as int) =~= l) by {
        assert(g5.take(g1.len() as int) =~= g1);
        assert(g5.take(l.len() as int) =~= g5.take(g1.len() as int).take(l.len() as int));
    }
    assert(g5[g4.len() - 1] == GEntry::Send(src, resp));
}

/// The open group was opened by a VoteResponse with these term / grant /
/// voter fields (the commit fields free): `poll`'s trigger binding.
pub open spec fn vote_resp_trigger(log: Seq<GEntry>, term: int, granted: bool, voter: int) -> bool {
    match seg_trigger(log) {
        Some(GEntry::Recv(_, LRaftMessage::VoteResponse { term: t, granted: g, voter: v, .. })) =>
            t == term && g == granted && v == voter,
        _ => false,
    }
}

pub use crate::protocol::Raft::ghost_log::{log_grows, lemma_log_grows_trans, lemma_log_grows_push, lemma_log_grows_keeps, lemma_log_grows_refl, lemma_log_grows_push_auto}; // [A11] moved to the ghost log (a broadcast lemma cannot live where it is broadcast)

pub use crate::protocol::Raft::ghost_log::{dangling_opener, lemma_last_boundary_ge_close, lemma_closed_prefix_le_last_boundary, lemma_log_grows_drop_opener}; // [A11] moved to the ghost log

pub use crate::ports::raftrs::certs::Cert; // [A11]

/// The exec fields the ghost operations leave alone: everything but `log`;
/// [A14 H2] and, for every operation but a `Ready` mark, the last certificate.
pub open spec fn ghost_frame<T: Storage>(pre: &Raft<T>, post: &Raft<T>) -> bool {
    &&& exec_frame(pre, post)
    &&& crate::ports::raftrs::certs::marks_kept(pre.log@, post.log@)
}

pub open spec fn exec_frame<T: Storage>(pre: &Raft<T>, post: &Raft<T>) -> bool {
    &&& post.r == pre.r
    &&& post.prs == pre.prs
    &&& post.msgs == pre.msgs
    &&& (post.c == pre.c && post.universe == pre.universe)
    &&& post.universe == pre.universe
}

impl<T: Storage> Raft<T> {
    /// The current voters: the incoming half of the configuration (the spec's
    /// `config`; the gate admits no learners).
    pub open spec fn voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view()
    }

    /// [A9-2] The voters of both halves (the spec's `voters_of`): under the gate,
    /// exactly the nodes with a progress.
    pub open spec fn all_voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view().union(self.prs.conf.voters.outgoing_view())
    }

    /// [A9-2] The outgoing view is empty exactly when the outgoing half is.
    pub proof fn lemma_stable_iff(&self)
        requires self.prs.conf.voters.outgoing_view().subset_of(self.universe()),
        ensures stable(self.outgoing_view()) <==> self.prs.conf.voters.outgoing_view() == Set::<u64>::empty(),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let out = self.prs.conf.voters.outgoing_view();
        if out == Set::<u64>::empty() {
            self.lemma_outgoing_view_empty();
        } else if stable(self.outgoing_view()) {
            assert(exists|x: u64| #[trigger] out.contains(x)) by {
                if forall|x: u64| !(#[trigger] out.contains(x)) { assert(out =~= Set::<u64>::empty()); }
            }
            let x = choose|x: u64| #[trigger] out.contains(x);
            assert(idx_view(self.universe(), out).contains(rank(self.universe(), x)));
            assert(false);
        }
    }

    /// [A9-2] The spec's voters of both halves are the index view of `all_voters`.
    pub proof fn lemma_voters_of_view(&self)
        requires self.voters().subset_of(self.universe()), self.prs.conf.voters.outgoing_view().subset_of(self.universe()),
        ensures voters_of(self.state_view()) =~= idx_view(self.universe(), self.all_voters()),
    {
        lemma_idx_view_union(self.universe(), self.voters(), self.prs.conf.voters.outgoing_view());
    }

    /// [A9] The static universe of ids (see `Raft::universe`): the index
    /// space of the spec's servers. The current voters are a subset of it.
    pub open spec fn universe(&self) -> Set<u64> {
        self.universe@
    }

    // [A14 H1, T2] The spec fields raft-rs does not keep (`votes_g()` ... `conf_g()`) are
    // read from the replay; their accessors are generated (`ghost_fields_gen.rs`).

    /// [A14 H3] The spec log the ghost log replays: what `RaftLog::log_view_over` reads
    /// at the positions the node holds no entry of (compacted away). Under `coupled`
    /// the view over it is itself: what the node holds agrees with the replay.
    pub open spec fn base(&self) -> Seq<LLogEntry> { replay(self.log@).log }

    /// The log as the spec reads it: the node's window, store and pending snapshot
    /// over the replay's compacted part.
    pub open spec fn log_view(&self) -> Seq<LLogEntry> { self.r.raft_log.log_view_over(self.base()) }

    /// alpha: the node as the spec's per-server state. `has_voted` is
    /// `vote != INVALID_ID` (raft-rs encodes "no vote" as id 0, which the
    /// gate keeps out of the id space: `config_in_gate_spec`); the
    /// candidate / leader bookkeeping is read from the ghost shadows.
    pub open spec fn state_view(&self) -> LState {
        LState {
            current_term: self.r.term as int,
            role: role_view(self.r.state),
            has_voted: self.r.vote != 0,
            voted_for: if self.r.vote == 0 { 0int } else { rank(self.universe(), self.r.vote) },
            log: self.log_view(),
            commit_index: self.r.raft_log.committed as int,
            votes_granted: self.votes_g(),
            match_index: self.match_g(),
            next_index: self.next_g(),
            pending_reads: self.reads_view(),
            served_ctxs: self.served_g(),
            config: self.config_view(),
            outgoing: self.outgoing_view(),
            conf_index: self.conf_g(),
        }
    }

    /// [A9-2] The outgoing half of a joint configuration, as server indices
    /// (empty in a stable configuration).
    pub open spec fn outgoing_view(&self) -> Set<int> {
        idx_view(self.universe(), self.prs.conf.voters.outgoing_view())
    }

    /// [A9-2] In a stable configuration the outgoing view is empty.
    pub proof fn lemma_outgoing_view_empty(&self)
        requires self.prs.conf.voters.outgoing_view() == Set::<u64>::empty(),
        ensures self.outgoing_view() =~= Set::<int>::empty(), stable(self.outgoing_view()),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert forall|x: int| !self.outgoing_view().contains(x) by {
            if self.outgoing_view().contains(x) {
                let v = choose|v: u64| #[trigger] self.prs.conf.voters.outgoing_view().contains(v) && x == rank(self.universe(), v);
            }
        }
    }

    /// [A9] V5: the applied configuration as server indices -- the current
    /// voters' ranks in the static universe.
    pub open spec fn config_view(&self) -> Set<int> {
        idx_view(self.universe(), self.voters())
    }

    /// [A8] V4: the i-th pending read of the leader's `ReadOnly`, as the
    /// spec's record: its context (viewed), the commit index it was queued
    /// with, the follower that forwarded it (none for a local read), and its
    /// acknowledgers (as server indices).
    pub open spec fn read_req_view(&self, i: int) -> LReadReq {
        read_req_view_of(self.r.read_only, self.universe(), self.r.id, i)
    }

    /// [A8] V4: the leader's read queue, in order. A function of the three
    /// fields it reads (not a closure over `self`), so that two states that
    /// agree on them have equal views by congruence.
    pub open spec fn reads_view(&self) -> Seq<LReadReq> {
        reads_view_of(self.r.read_only, self.universe(), self.r.id)
    }

    /// [A8] The read bookkeeping's ties to the configuration: a queued
    /// request was forwarded by a voter (or is local), its acknowledgers are
    /// voters, and reads are answered by quorum (`ReadOnlyOption::Safe`, the
    /// configuration gate).
    pub open spec fn reads_ok(&self) -> bool {
        &&& self.r.read_only.option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
        &&& forall|i: int| 0 <= i < self.r.read_only.len() ==> {
            let st = #[trigger] self.r.read_only.status_at(i);
            // [A9] nodes of the universe: a forwarder or acknowledger may have left
            // the configuration since (the quorum counts voters only)
            &&& (st.req.from == INVALID_ID || self.universe().contains(st.req.from))
            &&& st.acks@.subset_of(self.universe())
            // the leader's own acknowledgement is counted at the request (raft-rs
            // `add_request`): what the re-check's self-acknowledgement relies on
            &&& st.acks@.contains(self.r.id)
            // B32: a queued context is non-empty (its heartbeats carry it)
            &&& self.r.read_only.ctx_at(i).len() > 0
        }
    }

    /// [A8] The view's contexts are distinct: the queue's byte strings are
    /// (`ReadOnly::wf`) and the view is injective.
    pub proof fn lemma_reads_view_distinct(&self)
        requires self.wf(),
        ensures forall|i: int, j: int| 0 <= i < self.reads_view().len() && 0 <= j < self.reads_view().len() && i != j
            ==> (#[trigger] self.reads_view()[i]).ctx != (#[trigger] self.reads_view()[j]).ctx,
    {
        assert forall|i: int, j: int| 0 <= i < self.reads_view().len() && 0 <= j < self.reads_view().len() && i != j
            implies (#[trigger] self.reads_view()[i]).ctx != (#[trigger] self.reads_view()[j]).ctx by {
            if self.reads_view()[i].ctx == self.reads_view()[j].ctx {
                lemma_ctx_view_injective(self.r.read_only.ctx_at(i), self.r.read_only.ctx_at(j));
                assert(self.r.read_only.ctx_at(i) != self.r.read_only.ctx_at(j));
            }
        }
    }

    /// [A8] A pending context's place in the view.
    pub proof fn lemma_reads_view_pos(&self, ctx: Seq<u8>)
        requires self.wf(), self.r.read_only.has_ctx(ctx),
        ensures
            read_ctxs(self.reads_view()).contains(ctx_view(ctx)),
            read_pos(self.reads_view(), ctx_view(ctx)) == self.r.read_only.pos_of(ctx),
            0 <= self.r.read_only.pos_of(ctx) < self.reads_view().len(),
    {
        self.r.read_only.lemma_pos(ctx);
        let k = self.r.read_only.pos_of(ctx);
        self.lemma_reads_view_distinct();
        assert(self.reads_view()[k].ctx == ctx_view(ctx));
        lemma_read_pos_unique(self.reads_view(), ctx_view(ctx), k);
    }

    /// [A8] A context not in the queue is not in the view (the view is injective).
    pub proof fn lemma_reads_view_absent(&self, ctx: Seq<u8>)
        requires self.wf(), !self.r.read_only.has_ctx(ctx),
        ensures !read_ctxs(self.reads_view()).contains(ctx_view(ctx)),
    {
        lemma_read_ctxs_contains(self.reads_view(), ctx_view(ctx));
        if read_ctxs(self.reads_view()).contains(ctx_view(ctx)) {
            let j = choose|j: int| 0 <= j < self.reads_view().len() && (#[trigger] self.reads_view()[j]).ctx == ctx_view(ctx);
            lemma_ctx_view_injective(self.r.read_only.ctx_at(j), ctx);
            assert(self.r.read_only.has_ctx(ctx));
        }
    }

    /// [A8] Every send of the open segment is admitted by a label that admits any
    /// destination (a read's answers).
    pub proof fn lemma_seg_dsts_ok_free(&self, label: ActionLabel)
        requires forall|d: int| #[trigger] dst_ok(label, seg_trigger(self.log@), d),
        ensures seg_dsts_ok(self.log@, label),
    {
    }

    // -----------------------------------------------------------
    // [A8] The read queue's view across the bookkeeping's moves
    // -----------------------------------------------------------

    /// After `recv_ack` found the context: the view is `read_acked` of the
    /// view before.
    pub proof fn lemma_reads_view_after_ack(&self, pre: &Raft<T>, id: u64, ctx: Seq<u8>)
        requires
            pre.wf(), self.wf(), pre.gate_base(),
            self.voters() == pre.voters(), self.universe() == pre.universe(), self.r.id == pre.r.id,
            pre.r.read_only.has_ctx(ctx),
            self.r.read_only.read_index_queue@ == pre.r.read_only.read_index_queue@,
            ({
                let k = pre.r.read_only.pos_of(ctx);
                &&& forall|i: int| 0 <= i < self.r.read_only.len() && i != k ==> #[trigger] self.r.read_only.status_at(i) == pre.r.read_only.status_at(i)
                &&& self.r.read_only.status_at(k).req == pre.r.read_only.status_at(k).req
                &&& self.r.read_only.status_at(k).index == pre.r.read_only.status_at(k).index
                &&& self.r.read_only.status_at(k).acks@ == pre.r.read_only.status_at(k).acks@.insert(id)
            }),
        ensures self.reads_view() =~= read_acked(pre.reads_view(), ctx_view(ctx), rank(self.universe(), id)),
    {
        let voters = self.universe();
        let k = pre.r.read_only.pos_of(ctx);
        pre.r.read_only.lemma_pos(ctx);
        pre.lemma_reads_view_distinct();
        let cv = ctx_view(ctx);
        let after = read_acked(pre.reads_view(), cv, rank(voters, id));
        assert(self.reads_view().len() == after.len());
        assert forall|i: int| #![auto] 0 <= i < self.reads_view().len() implies self.reads_view()[i] == after[i] by {
            assert(self.r.read_only.ctx_at(i) == pre.r.read_only.ctx_at(i));
            if i == k {
                lemma_idx_view_insert(voters, pre.r.read_only.status_at(k).acks@, id);
                assert(pre.reads_view()[k].ctx == cv);
            } else {
                assert(pre.reads_view()[i].ctx != pre.reads_view()[k].ctx);
                assert(pre.reads_view()[i].ctx != cv);
            }
        }
    }

    /// [A9-2] A majority of a half of the configuration, on the view: `q` holds a
    /// majority of `half` exactly when its index view holds a majority of the
    /// half's (ranks are injective, so the views' intersection is the
    /// intersection's view).
    pub proof fn lemma_majority_of_view(u: Set<u64>, half: Set<u64>, q: Set<u64>)
        requires half.subset_of(u), q.subset_of(u), half.len() > 0,
        ensures
            majority_of(idx_view(u, q), idx_view(u, half)) <==> half.filter(|x: u64| q.contains(x)).len() >= half.len() / 2 + 1,
    {
        let g = half.filter(|x: u64| q.contains(x));
        assert(g =~= q.intersect(half));
        lemma_idx_view_len(u, g);
        lemma_idx_view_intersect(u, q, half);
        assert(idx_view(u, q).intersect(idx_view(u, half)) == idx_view(u, g));
        lemma_idx_view_len(u, half);
        assert(majority(idx_view(u, half)) == half.len() / 2 + 1);
    }

    /// [A9-2] The tracker's quorum test on a set of nodes decides the spec's
    /// `quorum_ok` on the views: a majority of the voters and, in a joint
    /// configuration, of the outgoing half.
    pub proof fn lemma_quorum_spec_view(&self, q: Set<u64>, r: bool)
        requires
            self.gate_base(), q.subset_of(self.universe()),
            r <==> crate::ports::raftrs::ProgressTracker::quorum_spec(self.prs.conf.voters, q),
        ensures r <==> quorum_ok(idx_view(self.universe(), q), self.config_view(), self.outgoing_view()),
    {
        let u = self.universe();
        let inc = self.voters();
        let out = self.prs.conf.voters.outgoing_view();
        assert(inc.len() > 0);
        Self::lemma_majority_of_view(u, inc, q);
        self.lemma_stable_iff();
        if out.len() == 0 {
            out.lemma_len0_is_empty();
            assert(out == Set::<u64>::empty());
        } else {
            assert(out != Set::<u64>::empty()) by { if out == Set::<u64>::empty() { assert(out.len() == 0); } }
            Self::lemma_majority_of_view(u, out, q);
        }
    }

    /// `has_quorum` on the acknowledgers decides the spec's quorum on the
    /// view (the acknowledgers are nodes of the universe, ranks are injective).
    pub proof fn lemma_quorum_on_view(&self, pre: &Raft<T>, acks: Set<u64>, ctx: Seq<u8>, r: bool)
        requires
            self.wf(), self.gate_base(), self.c_bound(),
            self.r.read_only.has_ctx(ctx),
            self.r.read_only.status_at(self.r.read_only.pos_of(ctx)).acks@ == acks,
            r <==> crate::ports::raftrs::ProgressTracker::quorum_spec(self.prs.conf.voters, acks),
        ensures r <==> read_quorum_reached(self.reads_view(), ctx_view(ctx), self.config_view(), self.outgoing_view()),
    {
        let u = self.universe();
        self.lemma_reads_view_pos(ctx);
        let k = self.r.read_only.pos_of(ctx);
        let cv = ctx_view(ctx);
        // [A9] the acknowledgers are nodes of the universe; the quorum counts the
        // voters among them (the configuration's intersection with the view)
        assert(acks.subset_of(u));
        assert(self.reads_view()[k].acks == idx_view(u, acks));
        self.lemma_quorum_spec_view(acks, r);
        self.lemma_reads_view_distinct();
        if read_quorum_reached(self.reads_view(), cv, self.config_view(), self.outgoing_view()) {
            let j = choose|j: int| 0 <= j < self.reads_view().len() && (#[trigger] self.reads_view()[j]).ctx == cv
                && quorum_ok(self.reads_view()[j].acks, self.config_view(), self.outgoing_view());
            assert(j == k);
        }
    }

    /// After `advance` found the context: the view is the rest of the
    /// acknowledged view past the settled read.
    pub proof fn lemma_reads_view_after_advance(&self, pre: &Raft<T>, ctx: Seq<u8>)
        requires
            pre.wf(), self.wf(),
            self.voters() == pre.voters(), self.universe() == pre.universe(), self.r.id == pre.r.id,
            pre.r.read_only.has_ctx(ctx),
            ({
                let k = pre.r.read_only.pos_of(ctx);
                &&& self.r.read_only.len() == pre.r.read_only.len() - (k + 1)
                &&& forall|i: int| 0 <= i < self.r.read_only.len() ==>
                        #[trigger] self.r.read_only.read_index_queue@[i] == pre.r.read_only.read_index_queue@[i + k + 1]
                        && self.r.read_only.status_at(i) == pre.r.read_only.status_at(i + k + 1)
            }),
        ensures self.reads_view() =~= pre.reads_view().skip(pre.r.read_only.pos_of(ctx) + 1),
    {
        let k = pre.r.read_only.pos_of(ctx);
        pre.r.read_only.lemma_pos(ctx);
        assert forall|i: int| 0 <= i < self.reads_view().len() implies self.reads_view()[i] == pre.reads_view()[i + k + 1] by {
            assert(self.r.read_only.ctx_at(i) == pre.r.read_only.ctx_at(i + k + 1));
        }
    }

    /// After `add_request` queued a fresh context: the view is the view
    /// before with the request's record pushed.
    pub proof fn lemma_reads_view_after_request(&self, pre: &Raft<T>, req: LReadReq, ctx: Seq<u8>)
        requires
            pre.wf(), self.wf(), pre.c_bound(),
            self.voters() == pre.voters(), self.universe() == pre.universe(), self.r.id == pre.r.id, (self.c == pre.c && self.universe == pre.universe),
            !pre.r.read_only.has_ctx(ctx),
            self.r.read_only.len() == pre.r.read_only.len() + 1,
            forall|i: int| 0 <= i < pre.r.read_only.len() ==>
                #[trigger] self.r.read_only.read_index_queue@[i] == pre.r.read_only.read_index_queue@[i]
                && self.r.read_only.status_at(i) == pre.r.read_only.status_at(i),
            self.r.read_only.ctx_at(pre.r.read_only.len()) == ctx,
            ({
                let st = self.r.read_only.status_at(pre.r.read_only.len());
                &&& req.ctx == ctx_view(ctx)
                &&& req.read_index == st.index as int
                &&& req.has_origin == (st.req.from != INVALID_ID && st.req.from != self.r.id)
                &&& req.origin == rank(self.universe(), st.req.from)
                &&& st.acks@ == Set::<u64>::empty().insert(self.r.id)
                &&& req.acks == Set::<int>::empty().insert(pre.c@.my_id)
            }),
        ensures self.reads_view() =~= pre.reads_view().push(req),
    {
        let n = pre.r.read_only.len();
        let voters = self.universe();
        assert forall|i: int| #![auto] 0 <= i < self.reads_view().len() implies self.reads_view()[i] == pre.reads_view().push(req)[i] by {
            if i < n {
                assert(self.r.read_only.ctx_at(i) == pre.r.read_only.ctx_at(i));
            } else {
                lemma_idx_view_insert(voters, Set::<u64>::empty(), self.r.id);
                assert(idx_view(voters, Set::<u64>::empty()) =~= Set::<int>::empty());
                assert(self.read_req_view(n) == req);
            }
        }
    }

    /// [A8] `reads_ok` survives a `ReadOnly` rewrite that keeps the queue and
    /// the status map (an acknowledgement of a context no longer pending).
    pub proof fn lemma_reads_ok_same_queue(&self, pre: &Raft<T>)
        requires
            pre.reads_ok(), self.voters() == pre.voters(), self.universe() == pre.universe(), self.r.id == pre.r.id,
            self.r.read_only.option == pre.r.read_only.option,
            self.r.read_only.read_index_queue@ == pre.r.read_only.read_index_queue@,
            self.r.read_only.pending_read_index@ == pre.r.read_only.pending_read_index@,
        ensures self.reads_ok(),
    {
        assert forall|i: int| 0 <= i < self.r.read_only.len() implies {
            let st = #[trigger] self.r.read_only.status_at(i);
            &&& (st.req.from == INVALID_ID || self.universe().contains(st.req.from))
            &&& st.acks@.subset_of(self.universe())
            &&& st.acks@.contains(self.r.id)
            &&& self.r.read_only.ctx_at(i).len() > 0
        } by {
            assert(self.r.read_only.status_at(i) == pre.r.read_only.status_at(i));
            assert(self.r.read_only.ctx_at(i) == pre.r.read_only.ctx_at(i));
        }
    }

    /// [A8] A read queued with the leader's own acknowledgement alone has no
    /// quorum on a cluster of two or more voters.
    pub proof fn lemma_read_request_no_quorum(reads: Seq<LReadReq>, req: LReadReq, config: Set<int>, outgoing: Set<int>, my_id: int)
        requires
            !read_ctxs(reads).contains(req.ctx),
            req.acks == Set::<int>::empty().insert(my_id),
            majority(config) >= 2,
        ensures !read_quorum_reached(reads.push(req), req.ctx, config, outgoing),
    {
        assert(req.acks.len() == 1) by {
            vstd::set::lemma_set_insert_len(Set::<int>::empty(), my_id);
        }
        assert(req.acks.intersect(config).len() <= 1) by {
            assert(req.acks.intersect(config).subset_of(req.acks));
            vstd::set_lib::lemma_len_subset(req.acks.intersect(config), req.acks);
        }
        lemma_read_ctxs_contains(reads, req.ctx);
        let pushed = reads.push(req);
        assert forall|j: int| 0 <= j < pushed.len() && (#[trigger] pushed[j]).ctx == req.ctx implies (pushed[j].acks.intersect(config).len() as int) < majority(config) by {
            if j < reads.len() {
                assert(reads[j].ctx == req.ctx);
                assert(false);
            } else {
                assert(pushed[j] == req);
            }
        }
    }


    /// [A8 B31] A read context this leader has not seen at its term: neither
    /// pending nor already answered (raft-rs asks the caller for a unique
    /// context per request; the certificate covers exactly that).
    pub open spec fn read_ctx_fresh(&self, ctx: Seq<u8>) -> bool {
        &&& !read_ctxs(self.reads_view()).contains(ctx_view(ctx))
        &&& !self.served_g().contains(ctx_view(ctx))
    }

    /// Coupling: the ghost log replays to the state view.
    pub open spec fn coupled(&self) -> bool {
        replay(self.log@) == self.state_view()
    }

    /// [A10] The reply an install records (`restore`): an AppendResponse at the
    /// commit index after the step, claiming a match there when it is a real
    /// position (the spec's `LInstallSnapshot`; the wire reply's view).
    pub open spec fn install_reply_view(&self) -> LRaftMessage {
        LRaftMessage::AppendResponse {
            term: self.r.term as int,
            success: self.r.raft_log.committed > 0,
            match_index: self.r.raft_log.committed as int,
            follower: rank(self.universe(), self.r.id),
            read_ctx: 0int,
        }
    }

    /// The ghost constants agree with the configuration: this node's id,
    /// the voter set, and the majority threshold (`util::majority`).
    pub open spec fn c_bound(&self) -> bool {
        &&& self.c@.my_id == rank(self.universe(), self.r.id)
        &&& self.c@.servers == Set::<int>::range(0, self.universe().len() as int)
        // [A9] the universe is the initial configuration
        &&& self.c@.init_config == idx_view(self.universe(), self.universe())
    }

    /// V1: the votes the tracker has recorded as granted (as server indices).
    pub open spec fn votes_view(&self) -> Set<int> {
        idx_view(self.universe(), self.prs.votes@.dom().filter(|id: u64| self.prs.votes@[id]))
    }

    /// V2: the followers' matched positions, without this node's own entry
    /// and without the zeros a fresh leader starts from (the spec's
    /// `match_index` starts empty and only ever records acknowledged
    /// positions, which are >= 1).
    pub open spec fn match_view(&self) -> Map<u64, u64> {
        Map::new(
            self.match_ids().map_by(rank_key(self.universe()), unrank_key(self.universe())),
            |k: u64| self.prs.progress@[unrank(self.universe(), k as int)].matched,
        )
    }

    /// The raft ids the match view records.
    pub open spec fn match_ids(&self) -> Set<u64> {
        self.prs.progress@.dom().filter(|id: u64| id != self.r.id && self.prs.progress@[id].matched > 0)
    }

    /// The ghost shadows agree with the tracker in the role that reads them
    /// (pre-audit V1/V2): a candidate's votes and a leader's match table.
    /// In the other roles the shadows are frozen at what the spec's own
    /// transitions left (`reset` sets votes to {} or {self}, match to {}).
    pub open spec fn role_inv(&self) -> bool {
        &&& self.r.state == StateRole::Candidate ==> self.votes_g() == self.votes_view()
        &&& self.r.state == StateRole::Leader ==> self.match_g() == self.match_view()
        // [A7] outside a candidacy the tally is empty (the spec only fills it from
        // Timeout; StepDown / LoseElection clear it): what lets a pre-candidate's
        // unmarked tally leave no ghost trace
        &&& (self.r.state == StateRole::Follower || self.r.state == StateRole::PreCandidate) ==> self.votes_g() == Set::<int>::empty()
        // [A8] reads are queued at the leader only; every other transition resets
        // the read bookkeeping (raft-rs `reset`), and the spec clears it there
        &&& self.r.state != StateRole::Leader ==> self.r.read_only.len() == 0 && self.served_g() == Set::<int>::empty()
    }

    /// The role-dependent part of the gate, broken while an inner mutator
    /// (reset, become_*) is half way through a role change.
    pub open spec fn gate_role(&self) -> bool {
        // a candidate or leader holds its own vote (raft-rs votes for itself
        // when it campaigns; the vote only moves at a term change)
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.vote == self.r.id
        // [0b-0] a candidate or leader is past term 0 (it incremented the term to campaign);
        // what keeps the leader's `maybe_commit` term match inside the log
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.term >= 1
        // a leader's progress table stays inside its (append-only) log
        // ([A10] and a snapshot it sent is a committed position: `prepare_send_snapshot` sends the store's)
        &&& self.r.state == StateRole::Leader ==> forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[id].next_idx <= self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_snapshot <= self.r.raft_log.spec_last_index()
        // [A9] a leader's configuration entries sit at or below `pending_conf_index`
        // (raft-rs sets it to the last index on election, to the entry's index on a
        // proposal): what makes "no pending change" mean "every one applied"
        &&& self.r.state == StateRole::Leader ==> log_conf_free(self.log_view(), self.r.pending_conf_index as int, self.r.raft_log.spec_last_index())
        // [A9] a (pre-)candidate found no committed configuration entry waiting to be
        // applied (raft-rs `hup`'s scan; `maybe_commit_by_vote` re-scans or steps down):
        // the election guard `timeout_ok` (the spec's `committed_confs_applied`) when the
        // campaign's segment closes. [A10] Stated from the applied configuration's index
        // (not the applied cursor): a snapshot's configuration counts as applied.
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::PreCandidate) ==>
                log_conf_free(self.log_view(), self.conf_g(), self.r.raft_log.committed as int)
        // [A9 B35] a leader is a voter of its configuration: it has not applied its own
        // removal (raft-rs keeps such a leader in office without a progress of its own and
        // aborts on the next commit or persist: `maybe_commit`, `on_persist_entries`;
        // findings.md 5 and 6). What the host promises through `apply_pre`.
        &&& self.r.state == StateRole::Leader ==> self.r.promotable
    }

    /// The first-submission gate as state: what `RawNode::new_gated` checks
    /// or copies from a gated `Config`, and what no in-gate step changes.
    pub open spec fn gate(&self) -> bool {
        &&& self.gate_base()
        &&& self.gate_role()
    }

    pub open spec fn gate_base(&self) -> bool {
        &&& self.r.id != 0
        // [A10] no `uncompacted` clause any more: compaction and snapshots are inside
        // the gate (the log view is total through the store's entry history and a
        // pending snapshot's prefix; `RaftLog::wf` keeps the dummy position known)
        // [0b-0] the store serves committed reads synchronously (raft-rs aborts otherwise)
        &&& self.r.raft_log.store.synchronous()
        &&& self.r.raft_log.spec_last_index() >= 0
        &&& self.r.pending_request_snapshot == INVALID_INDEX
        &&& !self.r.batch_append
        // [A9-2] the configuration's shape (raft-rs `check_invariants`): a progress exactly
        // for the tracked nodes (the voters of both halves and the learners), learners are
        // no voters, staged learners are voters of the outgoing half, and an automatic
        // leave is pending only in a joint configuration
        &&& self.prs.conf_shape_ok()
        &&& self.prs.conf.learners@.subset_of(self.universe())
        &&& self.prs.progress@.dom().subset_of(self.universe())
        // [A9] the configuration is never empty (raft-rs refuses to remove the last
        // voter: `apply_pre`); this node itself may have left it (a removed node
        // keeps running until its host stops it)
        &&& self.voters().len() > 0
        // [A9] recorded votes name nodes of the universe (a voter that voted may
        // have left the configuration since; the tally counts voters only)
        &&& self.prs.votes@.dom().subset_of(self.universe())
        // [A9] the voters stay inside the static universe (a change adding an
        // id outside it is outside the gate); node 0 is no node (raft-rs's
        // "no vote" / "no node"); the log view ranks in this universe
        &&& self.voters().subset_of(self.universe())
        &&& self.prs.conf.voters.outgoing_view().subset_of(self.universe())   // [A9-2]
        &&& self.all_voters().subset_of(self.universe())
        &&& self.universe().contains(self.r.id)   // this node is a node of the initial configuration
        &&& !self.universe().contains(INVALID_ID)
        &&& self.r.raft_log.universe@ == self.universe()
        // [A9] the applied configuration index (`conf_g`, the spec's
        // `conf_index`): a committed position; every configuration entry up to
        // `applied` has been applied (the host applies them in log order,
        // `apply_conf_change`, before it advances `applied`: `apply_ok`); until
        // the first one is, the configuration is the initial one
        &&& 0 <= self.conf_g() <= self.r.raft_log.committed
        &&& self.r.raft_log.applied <= self.r.raft_log.committed // (raft-rs's `applied_to` contract)
        // [A10] up to the applied cursor, or up to the snapshot the log was last restored
        // from (its configuration came with it): `conf_applied_floor`
        &&& log_conf_free(self.log_view(), self.conf_g(), self.conf_applied_floor())
        &&& (self.conf_g() == 0 ==> self.voters() == self.universe() && self.prs.conf.voters.outgoing_view() == Set::<u64>::empty())   // [A9-2] and stable
        // no progress asks for a snapshot (`request_snapshot` is gated); [A10] the `Snapshot`
        // progress state is inside (a leader's pending snapshot position is bounded in `gate_role`)
        &&& forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
        // [A8] the read bookkeeping names voters and answers by quorum
        &&& self.reads_ok()
        // [A12 B48] a non-zero limit (committed entries handed out for application beyond the
        // persisted position) is a leader's, raft-rs's scope (its demotion resets it), with no
        // snapshot pending: what keeps a pending snapshot ahead of every entry handed out
        &&& self.r.raft_log.max_apply_unpersisted_log_limit > 0 ==>
                (self.r.state == StateRole::Leader && self.r.raft_log.unstable.snapshot is None)
        // [A10] the persisted position sits below the unstable window (raft-rs's invariant)
        &&& self.r.raft_log.persisted < self.r.raft_log.unstable.offset
        // [A10 B42] the store's persisted hard state is one this node handed out
        &&& self.r.store_hs_core_ok()
        // [A10] a pending snapshot is one the boundary admitted
        &&& self.r.raft_log.unstable.snapshot is Some ==> snapshot_ok(self.universe(), self.c@, self.r.raft_log.unstable.snapshot.unwrap())
    }

    /// [A10] The position up to which every configuration entry is applied: the
    /// applied cursor, or the snapshot the log was last restored from when the host
    /// has not yet applied it (raft-rs's `hup` scans from a pending snapshot's index:
    /// a snapshot carries its configuration, `restore` installs it).
    pub open spec fn conf_applied_floor(&self) -> int {
        let a = self.r.raft_log.applied as int;
        let f = self.r.raft_log.spec_first_index() - 1;
        if a >= f { a } else { f }
    }

    /// [A10 B39] The node has applied the snapshot its log was last restored from,
    /// or that snapshot is still pending (raft-rs's `hup` scans from `applied + 1`,
    /// which a persisted-but-unapplied snapshot has compacted away: the scan aborts).
    pub open spec fn snapshot_applied(&self) -> bool {
        self.r.raft_log.unstable.snapshot is Some || self.r.raft_log.applied + 1 >= self.r.raft_log.spec_first_index()
    }

    /// [A10] What a step leaves of a pending snapshot: the one there was, or a new
    /// one at or above the commit index the step started from (`restore` refuses
    /// lower ones). What keeps `RawNode`'s apply cursor below a pending snapshot.
    pub open spec fn snap_kept(pre: &Raft<T>, post: &Raft<T>) -> bool {
        post.r.raft_log.unstable.snapshot is Some ==>
            (post.r.raft_log.unstable.snapshot == pre.r.raft_log.unstable.snapshot
             || post.r.raft_log.unstable.snapshot.unwrap().spec_metadata().index >= pre.r.raft_log.committed)
    }

    /// The role-independent core of `inv_mid`: what every inner mutator
    /// keeps, whatever role it is moving the node to.
    pub open spec fn inv_core(&self) -> bool {
        &&& self.wf()
        &&& self.gate_base()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& self.certs_ok()
        &&& self.read_outs_ok() // [A13 F2]
    }

    /// [A11, A14 H2] See `certs.rs`: the certificates this node handed its host,
    /// read off the `Ready` marks of its log.
    pub open spec fn cert_ok(&self, k: Cert) -> bool {
        crate::ports::raftrs::certs::cert_ok_of(k, self.c@, self.universe())
    }

    /// The certificate the log carries now: the log as it stands, its state and hard state.
    pub open spec fn cert_now(&self, n: u64) -> Cert {
        Cert { log: self.log@, view: self.state_view(), durable: self.spec_hard_state(), number: n }
    }

    /// The last certificate handed out (the last `Ready` mark's).
    pub open spec fn last_cert(&self) -> Cert {
        crate::ports::raftrs::certs::last_cert(self.log@)
    }

    pub open spec fn has_ready(&self) -> bool {
        crate::ports::raftrs::certs::has_ready(self.log@)
    }

    /// Every `Ready` mark of the log carries a certificate (`certs_ok_of`, opaque).
    /// What a crash leaves is the durable one (`durable_cert`); a restart resumes
    /// from it (`new_from_store`).
    pub open spec fn certs_ok(&self) -> bool {
        crate::ports::raftrs::certs::certs_ok_of(self.c@, self.universe(), self.log@)
    }

    /// [A13 F2] Every read output waiting for the next `Ready` is a completed read,
    /// witnessed in the ghost log (`outputs.rs`).
    pub open spec fn read_outs_ok(&self) -> bool {
        crate::ports::raftrs::outputs::read_outs_ok_of(self.r.read_states@, self.log@)
    }

    /// [A14 L3] The conjuncts of `inv_core` a function re-establishes without a
    /// word about them, when it leaves the queue, the id, the constants and the
    /// read outputs alone and only grows the log without a `Ready` mark: the
    /// wire rule, the certificates, the read-output witnesses, the constants'
    /// binding. A caller derives them after such a function instead of the
    /// function promising them.
    pub proof fn lemma_core_frame(pre: &Raft<T>, post: &Raft<T>)
        requires
            pre.wire_ok(), pre.certs_ok(), pre.read_outs_ok(), pre.c_bound(),
            post.msgs == pre.msgs, post.r.id == pre.r.id, post.r.read_states == pre.r.read_states,
            post.c == pre.c, post.universe == pre.universe,
            log_grows(pre.log@, post.log@), crate::ports::raftrs::certs::marks_kept(pre.log@, post.log@),
            log_wf(post.log@),
        ensures post.wire_ok(), post.certs_ok(), post.read_outs_ok(), post.c_bound(),
    {
        assert forall|i: int| 0 <= i < post.msgs@.len() implies post.wire_msg_ok(#[trigger] post.msgs@[i]) by {
            let m = post.msgs@[i];
            assert(pre.wire_msg_ok(m));
            if modeled_msg_type(m.msg_type) {
                lemma_comps_recorded_prefix(pre.log@, post.log@, pre.universe(), m, msg_view_count(m));
            }
        }
        crate::ports::raftrs::certs::lemma_certs_grow_kept(pre.c@, pre.universe(), pre.log@, post.log@);
        assert(crate::ports::raftrs::outputs::openers_at_boundaries(post.log@)); // W1 of `log_wf`
        crate::ports::raftrs::outputs::lemma_read_outs_grow(pre.r.read_states@, pre.log@, post.log@);
    }

    /// At a boundary the log as it stands is a certificate.
    pub proof fn lemma_cert_now_ok(&self, n: u64)
        requires self.inv(),
        ensures self.cert_ok(self.cert_now(n)),
    {
    }

    /// [A14 H2] Records a `Ready` handed to the host: a mark carrying the Ready's
    /// number and the hard state it reports. The certificate is the log before it.
    pub fn ghost_mark_ready(&mut self, Ghost(n): Ghost<u64>)
        requires old(self).inv(),
        ensures
            self.inv(),
            self.log@ == old(self).log@.push(crate::ports::raftrs::certs::ready_mark_of(old(self).spec_hard_state(), n)),
            exec_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
            self.has_ready(), self.last_cert() == old(self).cert_now(n),
    {
        let ghost l = self.log@;
        let ghost e = crate::ports::raftrs::certs::ready_mark_of(self.spec_hard_state(), n);
        proof { self.lemma_cert_now_ok(n); }
        self.log = Ghost(l.push(e));
        proof {
            crate::protocol::Raft::ghost_log::lemma_push_mark(l, e->Mark_0, self.c@);
            lemma_routed_push_non_close(l, e);
            self.lemma_wire_ok_push(l, e);
            crate::ports::raftrs::certs::lemma_certs_push_ready(self.c@, self.universe(), l, old(self).spec_hard_state(), n);
        }
    }

    /// [A14 H2] Records the host's report "persisted up to `n`".
    pub fn ghost_mark_persisted(&mut self, Ghost(n): Ghost<u64>)
        requires old(self).inv(),
        ensures
            self.inv(),
            self.log@ == old(self).log@.push(crate::ports::raftrs::certs::persisted_mark_of(n)),
            ghost_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
            old(self).has_ready() ==> self.has_ready() && self.last_cert() == old(self).last_cert(),
    {
        let ghost l = self.log@;
        let ghost e = crate::ports::raftrs::certs::persisted_mark_of(n);
        self.log = Ghost(l.push(e));
        proof {
            crate::protocol::Raft::ghost_log::lemma_push_mark(l, e->Mark_0, self.c@);
            lemma_routed_push_non_close(l, e);
            self.lemma_wire_ok_push(l, e);
            crate::ports::raftrs::certs::lemma_last_ready_push(l, e);
        }
    }

    /// Routing tickets. A segment with no sends routes trivially; a segment
    /// whose sends all go to `d` routes under any label that admits `d`.
    pub proof fn lemma_seg_dsts_ok_no_sends(&self, label: ActionLabel)
        requires seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
        ensures seg_dsts_ok(self.log@, label),
    {
        lemma_no_send_entries(self.log@, last_boundary(self.log@), self.log@.len() as int);
    }

    pub proof fn lemma_seg_dsts_ok_to(&self, d: int, label: ActionLabel)
        requires
            seg_sends_to(self.log@, d),
            dst_ok(label, seg_trigger(self.log@), d),
        ensures seg_dsts_ok(self.log@, label),
    {
    }

    /// The open segment is at a boundary: no write and no send since the
    /// last opener or close (a fresh group, or a group whose previous action
    /// just closed).
    pub open spec fn at_boundary(&self) -> bool {
        &&& seg_state(self.log@) == replay(self.log@)
        &&& seg_sends(self.log@) == Seq::<LRaftMessage>::empty()
    }

    /// The RequestVote this node broadcasts when it campaigns, as the spec
    /// sees it (LTimeout's one sent packet).
    pub open spec fn rv_view(&self) -> LRaftMessage {
        let last = self.r.raft_log.spec_last_index();
        LRaftMessage::RequestVote {
            term: self.r.term as int,
            candidate: rank(self.universe(), self.r.id),
            last_log_index: last,
            last_log_term: if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) },
        }
    }

    /// This node's commit position as the CommitInfo it shares (LShareCommit's
    /// one packet): what a (pre-)vote request or a refusal carries beside the
    /// vote (raft-rs `commit_info()`).
    pub open spec fn share_view(&self) -> LRaftMessage {
        let committed = self.r.raft_log.committed as int;
        LRaftMessage::CommitInfo {
            term: self.r.term as int,
            commit: committed,
            commit_term: if committed == 0 { 0int } else { self.r.raft_log.spec_term_at(committed) },
        }
    }

    /// The label of the share of `share_view`.
    pub open spec fn share_label(&self) -> ActionLabel {
        let committed = self.r.raft_log.committed as int;
        ActionLabel::ShareCommit {
            commit: committed,
            commit_term: if committed == 0 { 0int } else { self.r.raft_log.spec_term_at(committed) },
        }
    }

    /// Emission rule E1: every message of a modeled type queued for the wire
    /// is this node's and a copy of a `Send` recorded in the ghost log.
    /// [A7-1] A message of an unmodeled type (pre-vote, forwarded proposal,
    /// transfer, timeout-now) carries no obligation: it is a wire message
    /// with zero semantic sends (BR1 with k = 0), outside the certificate;
    /// the receiving node never opens a `Recv` group for it either.
    pub open spec fn wire_ok(&self) -> bool {
        forall|i: int| 0 <= i < self.msgs@.len() ==> self.wire_msg_ok(#[trigger] self.msgs@[i])
    }

    /// What E1 asks of one queued message.
    pub open spec fn wire_msg_ok(&self, m: Message) -> bool {
        modeled_msg_type(m.msg_type) ==> (m.from == self.r.id && self.wire_recorded(m))
    }

    /// The `Send` a queued wire message copies: same view, and the same
    /// destination unless it is a broadcast (RequestVote copies go to every
    /// server from one semantic send).
    // [A7-5 BR1] every component (an append's entries) has its own Send
    pub open spec fn wire_recorded(&self, m: Message) -> bool {
        comps_recorded_in(self.log@, self.universe(), m, msg_view_count(m))
    }

    /// The mid-action invariant: everything `inv` says except that the log
    /// is fully closed. What the port's inner mutators (reset, become_*)
    /// require and preserve while a segment is open.
    pub open spec fn inv_mid(&self) -> bool {
        &&& self.inv_mid_sans_promotable()
        &&& self.promotable_ok()
    }

    /// [A13] The open group was not opened by a read answer's receipt: what a
    /// spontaneous close needs (`label_compatible`, W2). A Tick group, or a group a
    /// message of another type opened.
    pub open spec fn no_read_answer_trigger(&self) -> bool {
        seg_trigger(self.log@) is Some ==> !crate::protocol::Raft::ghost_log::read_answer_trigger(seg_trigger(self.log@).unwrap())
    }

    /// [A13 F2] `inv_mid` without `read_outs_ok`: what `answer_reads` carries between
    /// pushing a local read's output and closing the segment that witnesses it.
    pub open spec fn inv_mid_no_outs(&self) -> bool {
        &&& self.wf_sans_promotable()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& self.certs_ok()
        &&& self.promotable_ok()
    }

    pub proof fn lemma_inv_mid_split(&self)
        ensures self.inv_mid() <==> (self.inv_mid_no_outs() && self.read_outs_ok()),
    {
    }

    /// [A9] `inv_mid` without `promotable_ok`: what `apply_conf_change` has after the
    /// progress table changed and before `post_conf_change` sets `promotable` from it.
    pub open spec fn inv_mid_sans_promotable(&self) -> bool {
        &&& self.wf_sans_promotable()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& self.certs_ok() // [A11]
        &&& self.read_outs_ok() // [A13 F2]
    }

    /// [A9] `inv` without `promotable_ok` (see `inv_mid_sans_promotable`).
    pub open spec fn inv_sans_promotable(&self) -> bool {
        &&& self.inv_mid_sans_promotable()
        &&& fully_closed(self.log@)
    }

    /// The handler-boundary invariant. Deliberately broken mid-action
    /// (an open segment); re-established at every `close_seg`.
    pub open spec fn inv(&self) -> bool {
        &&& self.inv_mid()
        &&& fully_closed(self.log@)
    }

    /// The open segment is untouched: same start state, same sends so far,
    /// same trigger.
    pub open spec fn seg_frame(pre: &Raft<T>, post: &Raft<T>) -> bool {
        &&& seg_state(post.log@) == seg_state(pre.log@)
        &&& seg_sends(post.log@) == seg_sends(pre.log@)
        &&& seg_trigger(post.log@) == seg_trigger(pre.log@)
    }

    /// The ghost fields the leader's own sends never touch (the log grows).
    pub open spec fn same_ghost(pre: &Raft<T>, post: &Raft<T>) -> bool {
        &&& (post.c == pre.c && post.universe == pre.universe)
        &&& post.universe == pre.universe
        &&& post.votes_g() == pre.votes_g()
        &&& post.match_g() == pre.match_g()
        &&& post.next_g() == pre.next_g() && post.conf_g() == pre.conf_g()
        &&& post.served_g() == pre.served_g()
        &&& crate::ports::raftrs::certs::marks_kept(pre.log@, post.log@) // [A14 H2]
    }

    /// `inv` without `wire_ok`: what holds between a `RaftCore` send and the
    /// `ghost_emit` that records it.
    pub open spec fn inv_but_wire(&self) -> bool {
        &&& self.wf()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& fully_closed(self.log@)
        &&& self.certs_ok() // [A11]
        &&& self.read_outs_ok() // [A13 F2]
    }

    /// What a `RaftCore` sender leaves behind for `ghost_emit`: the node is
    /// [A7-3] A commit-group assignment changes no modeled state: `inv`
    /// survives one progress's `commit_group_id` moving (everything else equal).
    pub proof fn lemma_inv_after_group_change(pre: &Raft<T>, post: &Raft<T>, id: u64)
        requires
            pre.inv(),
            pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, crate::ports::raftrs::Progress {
                commit_group_id: post.prs.progress@[id].commit_group_id, ..pre.prs.progress@[id] }),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.r == pre.r, post.msgs == pre.msgs, post.log == pre.log, (post.c == pre.c && post.universe == pre.universe),
            post.votes_g() == pre.votes_g(), post.match_g() == pre.match_g(), post.next_g() == pre.next_g() && post.conf_g() == pre.conf_g(),
            post.served_g() == pre.served_g(), // [A11]
        ensures post.inv(),
    {
        assert(post.prs.progress@[id].wf());
        crate::ports::raftrs::ProgressTracker::lemma_wf_insert(pre.prs, post.prs, id, post.prs.progress@[id]);
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert forall|k: u64| #[trigger] post.prs.progress@.contains_key(k) implies
            pre.prs.progress@.contains_key(k)
            && post.prs.progress@[k].matched == pre.prs.progress@[k].matched
            && post.prs.progress@[k].next_idx == pre.prs.progress@[k].next_idx
            && post.prs.progress@[k].pending_request_snapshot == pre.prs.progress@[k].pending_request_snapshot
            && post.prs.progress@[k].pending_snapshot == pre.prs.progress@[k].pending_snapshot
            && post.prs.progress@[k].state == pre.prs.progress@[k].state by {}
        assert(post.voters() == pre.voters());
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.match_view() =~= pre.match_view());
        assert(post.wf());
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.c_bound());
        assert(post.state_view() == pre.state_view());
        assert(post.coupled());
        assert(post.role_inv());
        assert(post.wire_ok()) by {
            assert forall|i: int| 0 <= i < post.msgs@.len() implies post.wire_msg_ok(#[trigger] post.msgs@[i]) by {
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            }
        }
    }

    /// [A7-4] The activity sweep of `check_quorum` (`quorum_recently_active`)
    /// touches only `recent_active`, a field no view reads: `inv` survives it.
    pub proof fn lemma_inv_after_recent_active(pre: &Raft<T>, post: &Raft<T>)
        requires
            pre.inv(),
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
            forall|id: u64| #[trigger] post.prs.progress@.contains_key(id) ==>
                post.prs.progress@[id] == (crate::ports::raftrs::Progress {
                    recent_active: post.prs.progress@[id].recent_active, ..pre.prs.progress@[id] }),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.r == pre.r, post.msgs == pre.msgs, post.log == pre.log, (post.c == pre.c && post.universe == pre.universe),
            post.votes_g() == pre.votes_g(), post.match_g() == pre.match_g(), post.next_g() == pre.next_g() && post.conf_g() == pre.conf_g(),
            post.served_g() == pre.served_g(), // [A11]
        ensures post.inv(),
    {
        assert forall|k: u64| #[trigger] post.prs.progress@.contains_key(k) implies
            pre.prs.progress@.contains_key(k)
            && post.prs.progress@[k].wf()
            && post.prs.progress@[k].matched == pre.prs.progress@[k].matched
            && post.prs.progress@[k].next_idx == pre.prs.progress@[k].next_idx
            && post.prs.progress@[k].pending_request_snapshot == pre.prs.progress@[k].pending_request_snapshot
            && post.prs.progress@[k].pending_snapshot == pre.prs.progress@[k].pending_snapshot
            && post.prs.progress@[k].state == pre.prs.progress@[k].state by {
            assert(pre.prs.progress@[k].wf());
        }
        assert(post.prs.wf());
        assert(post.voters() == pre.voters());
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.match_view() =~= pre.match_view());
        assert(post.wf());
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.c_bound());
        assert(post.state_view() == pre.state_view());
        assert(post.coupled());
        assert(post.role_inv());
        assert(post.wire_ok()) by {
            assert forall|i: int| 0 <= i < post.msgs@.len() implies post.wire_msg_ok(#[trigger] post.msgs@[i]) by {
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            }
        }
    }

    /// `inv` except for the wire (the progress of `to` moved inside the
    /// bounds `send_post` keeps), and the queue grew by its sends.
    pub proof fn lemma_after_send(pre: &Raft<T>, post: &Raft<T>, to: u64)
        requires
            pre.wf(), pre.gate(), pre.c_bound(), pre.coupled(), pre.role_inv(),
            pre.r.state == StateRole::Leader,
            pre.prs.progress@.contains_key(to),
            post.r == pre.r,
            post.log == pre.log, (post.c == pre.c && post.universe == pre.universe), post.votes_g() == pre.votes_g(),
            post.match_g() == pre.match_g(), post.next_g() == pre.next_g() && post.conf_g() == pre.conf_g(), post.served_g() == pre.served_g(),
            post.prs.progress@ == pre.prs.progress@.insert(to, post.prs.progress@[to]),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.prs.wf(),
            pre.r.send_post(pre.prs.progress@[to], post.prs.progress@[to]),
        ensures
            post.wf(), post.gate(), post.c_bound(), post.coupled(), post.role_inv(),
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
    {
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert forall|id: u64| #[trigger] pre.prs.progress@.contains_key(id) implies
            post.prs.progress@[id].matched == pre.prs.progress@[id].matched
            && post.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
            && post.prs.progress@[id].pending_snapshot <= post.r.raft_log.spec_last_index()
            && post.prs.progress@[id].matched <= post.r.raft_log.spec_last_index()
            && post.prs.progress@[id].next_idx <= post.r.raft_log.spec_last_index() + 1 by {
            if id != to {
                assert(post.prs.progress@[id] == pre.prs.progress@[id]);
            }
        }
        Self::lemma_match_view_same(pre, post);
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.role_inv());
        assert(post.wf());
    }

    /// The match view only reads `matched`: progress updates that leave it
    /// alone (a send, a heartbeat acknowledgement) leave the view alone.
    pub proof fn lemma_match_view_same(pre: &Raft<T>, post: &Raft<T>)
        requires
            post.r.id == pre.r.id,
            post.universe == pre.universe,
            post.prs.conf == pre.prs.conf,
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
            post.prs.progress@.dom().subset_of(post.universe()),
            forall|id: u64| #[trigger] pre.prs.progress@.contains_key(id) && id != pre.r.id ==>
                post.prs.progress@[id].matched == pre.prs.progress@[id].matched,
        ensures
            post.match_view() == pre.match_view(),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.voters() == pre.voters());
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            post.match_view()[k] == pre.match_view()[k] by {
            let id = unrank_key(post.universe())(k);
            assert(post.match_ids().contains(id));
        }
        assert(post.match_view() =~= pre.match_view());
    }

    /// A message this leader may put on the wire, as `RaftCore`'s senders
    /// characterize it, addressed to a configured peer other than itself.
    pub open spec fn leader_send_ok(&self, m: Message) -> bool {
        &&& self.prs.progress@.contains_key(m.to)
        &&& m.to != self.r.id
        &&& (self.r.append_send_ok(m, m.to)
            || self.r.heartbeat_send_ok(m, m.to, self.prs.progress@[m.to].matched)
            || self.r.snapshot_send_ok(m, m.to, self.base()))   // [A10]
        // [A8] a heartbeat's context is a pending read's (LSendAppendEntries's read_ctx guard)
        &&& (m.msg_type == MessageType::MsgHeartbeat && m.context@.len() > 0
                ==> read_ctxs(self.reads_view()).contains(ctx_view(m.context@)))
    }

    // -----------------------------------------------------------
    // Ghost-only operations
    // -----------------------------------------------------------

    /// `wire_ok` only needs the log to keep what it has: a push keeps it.
    /// `wire_recorded` on a log prefix.
    pub open spec fn wire_recorded_in(&self, l: Seq<GEntry>, m: Message) -> bool {
        comps_recorded_in(l, self.universe(), m, msg_view_count(m))
    }

    /// `wire_msg_ok` on a log prefix.
    pub open spec fn wire_msg_ok_in(&self, l: Seq<GEntry>, m: Message) -> bool {
        modeled_msg_type(m.msg_type) ==> (m.from == self.r.id && self.wire_recorded_in(l, m))
    }

    pub proof fn lemma_wire_ok_push(&self, l: Seq<GEntry>, e: GEntry)
        requires
            self.log@ == l.push(e),
            forall|i: int| 0 <= i < self.msgs@.len() ==> self.wire_msg_ok_in(l, #[trigger] self.msgs@[i]),
        ensures
            self.wire_ok(),
    {
        let w = raft_wire(self.universe());
        assert(self.log@.take(l.len() as int) =~= l);
        lemma_wire_ok_iff(l, self.universe(), self.msgs@, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_grow::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(l, self.log@, w, self.msgs@, self.r.id);
        lemma_wire_ok_iff(self.log@, self.universe(), self.msgs@, self.r.id);
    }

    /// Opens a message-triggered group with the received message's view.
    pub fn open_recv(&mut self, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            self.coupled(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Recv(src, m)));
        proof {
            lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
            lemma_routed_push_non_close(l, GEntry::Recv(src, m));
            self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
        }
    }

    /// `open_recv` for a wire message, a no-op for a local one (raft-rs
    /// reads term 0 as local): `step`'s entry.
    pub fn open_recv_if(&mut self, Ghost(wire): Ghost<bool>, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            wire ==> self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            !wire ==> self.log@ == old(self).log@,
            wire ==> seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            !wire ==> fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            self.at_boundary(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if wire { l.push(GEntry::Recv(src, m)) } else { l });
        proof {
            if wire {
                lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
                lemma_routed_push_non_close(l, GEntry::Recv(src, m));
                self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
            } else {
                crate::protocol::Raft::ghost_log::lemma_fully_closed_props(l);
            }
        }
    }

    /// [A7] `open_recv_if` for a log that is closed only when the receipt is
    /// recorded: a pre-vote answer that won ran the election (which closed the
    /// log) and is then received again for the commit position it may carry.
    pub fn reopen_recv_if(&mut self, Ghost(wire): Ghost<bool>, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv_mid(),
            wire ==> fully_closed(old(self).log@),
        ensures
            wire ==> self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            !wire ==> self.log@ == old(self).log@,
            wire ==> seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            wire ==> self.at_boundary(),
            replay(self.log@) == replay(old(self).log@),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if wire { l.push(GEntry::Recv(src, m)) } else { l });
        proof {
            if wire {
                lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
                lemma_routed_push_non_close(l, GEntry::Recv(src, m));
                self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
            }
        }
    }

    /// Opens a spontaneous group (timer, client input, leader-driven push).
    pub fn open_tick(&mut self)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Tick),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Tick),
            self.coupled(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Tick));
        proof {
            lemma_seg_open(l, GEntry::Tick, self.c@);
            lemma_routed_push_non_close(l, GEntry::Tick);
            self.lemma_wire_ok_push(l, GEntry::Tick);
        }
    }

    /// Records one write to protocol state. Appended right after the
    /// port's own write; the caller re-establishes `coupled`.
    pub fn ghost_set(&mut self, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Set(f, v)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == apply_set(replay(old(self).log@), f, v),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            forall|d: int| #[trigger] seg_sends_to(old(self).log@, d) ==> seg_sends_to(self.log@, d),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Set(f, v)));
        proof {
            lemma_seg_set(l, f, v, self.c@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Set(f, v)); }
            if routed(l) { lemma_routed_push_non_close(l, GEntry::Set(f, v)); }
            lemma_last_boundary_push_non_close(l, GEntry::Set(f, v));
            assert forall|d: int| #[trigger] seg_sends_to(l, d) implies seg_sends_to(self.log@, d) by {
                assert forall|t: int| last_boundary(self.log@) <= t < self.log@.len() && (#[trigger] self.log@[t]) is Send
                    implies self.log@[t]->Send_0 == d by {
                    assert(self.log@[t] == l[t]);
                }
            }
        }
    }

    /// Records a semantic send. The wire copy (`msgs.push`) is the port's
    /// own statement; `wire_ok` binds it to this entry.
    pub fn ghost_send(&mut self, Ghost(dst): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Send(dst, m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@).push(m),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            self.log@[self.log@.len() - 1] == GEntry::Send(dst, m),
            seg_sends(old(self).log@) == Seq::<LRaftMessage>::empty() ==> seg_sends_to(self.log@, dst),
            seg_sends_to(old(self).log@, dst) ==> seg_sends_to(self.log@, dst),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Send(dst, m)));
        proof {
            lemma_seg_send(l, dst, m, self.c@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Send(dst, m)); }
            if routed(l) { lemma_routed_push_non_close(l, GEntry::Send(dst, m)); }
            Self::lemma_seg_sends_to_push_send(l, dst, m);
        }
    }

    /// Pushing `Send(dst, _)` keeps (or, from an empty segment, establishes)
    /// "all sends go to dst".
    pub proof fn lemma_seg_sends_to_push_send(l: Seq<GEntry>, dst: int, m: LRaftMessage)
        ensures
            seg_sends(l) == Seq::<LRaftMessage>::empty() ==> seg_sends_to(l.push(GEntry::Send(dst, m)), dst),
            seg_sends_to(l, dst) ==> seg_sends_to(l.push(GEntry::Send(dst, m)), dst),
    {
        let e = GEntry::Send(dst, m);
        let p = l.push(e);
        lemma_last_boundary_push_non_close(l, e);
        if seg_sends(l) == Seq::<LRaftMessage>::empty() {
            lemma_no_send_entries(l, last_boundary(l), l.len() as int);
        }
        if seg_sends(l) == Seq::<LRaftMessage>::empty() || seg_sends_to(l, dst) {
            assert forall|t: int| last_boundary(p) <= t < p.len() && (#[trigger] p[t]) is Send
                implies p[t]->Send_0 == dst by {
                if t < l.len() { assert(p[t] == l[t]); }
            }
        }
    }

    /// Closes the open segment as one atomic action.
    pub fn close_seg(&mut self, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
            action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                         old(self).c@, seg_sends(old(self).log@)),
            label_compatible(label, seg_trigger(old(self).log@)),
            seg_dsts_ok(old(self).log@, label),
        ensures
            self.log@ == old(self).log@.push(GEntry::Close(label)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.at_boundary(),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        proof { lemma_seg_close(l, label, self.c@); }
        self.log = Ghost(self.log@.push(GEntry::Close(label)));
        proof {
            crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Close(label)); }
            if routed(l) { lemma_routed_push_close(l, label); }
        }
    }

    /// `ghost_set` under a ghost condition (the write happened iff `cond`;
    /// the exec statement decided, the ghost side follows).
    pub fn ghost_set_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Set(f, v)),
            !cond ==> self.log@ == old(self).log@,
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == (if cond { apply_set(replay(old(self).log@), f, v) } else { replay(old(self).log@) }),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            forall|d: int| #[trigger] seg_sends_to(old(self).log@, d) ==> seg_sends_to(self.log@, d),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if cond { l.push(GEntry::Set(f, v)) } else { l });
        proof {
            if cond {
                lemma_seg_set(l, f, v, self.c@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Set(f, v)); }
                if routed(l) { lemma_routed_push_non_close(l, GEntry::Set(f, v)); }
                lemma_last_boundary_push_non_close(l, GEntry::Set(f, v));
                assert forall|d: int| #[trigger] seg_sends_to(l, d) implies seg_sends_to(self.log@, d) by {
                    assert forall|t: int| last_boundary(self.log@) <= t < self.log@.len() && (#[trigger] self.log@[t]) is Send
                        implies self.log@[t]->Send_0 == d by {
                        assert(self.log@[t] == l[t]);
                    }
                }
            }
        }
    }

    /// `ghost_send` under a ghost condition.
    pub fn ghost_send_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(dst): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Send(dst, m)),
            !cond ==> self.log@ == old(self).log@,
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == (if cond { seg_sends(old(self).log@).push(m) } else { seg_sends(old(self).log@) }),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            cond ==> self.log@[self.log@.len() - 1] == GEntry::Send(dst, m),
            (cond && seg_sends(old(self).log@) == Seq::<LRaftMessage>::empty()) ==> seg_sends_to(self.log@, dst),
            (cond && seg_sends_to(old(self).log@, dst)) ==> seg_sends_to(self.log@, dst),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if cond { l.push(GEntry::Send(dst, m)) } else { l });
        proof {
            if cond {
                lemma_seg_send(l, dst, m, self.c@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Send(dst, m)); }
                if routed(l) { lemma_routed_push_non_close(l, GEntry::Send(dst, m)); }
                Self::lemma_seg_sends_to_push_send(l, dst, m);
            }
        }
    }

    /// `close_seg` under a ghost condition; when the condition is false the
    /// segment must already be at a boundary (nothing to close).
    pub fn close_seg_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
            cond ==> action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                                  old(self).c@, seg_sends(old(self).log@)),
            cond ==> label_compatible(label, seg_trigger(old(self).log@)),
            cond ==> seg_dsts_ok(old(self).log@, label),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Close(label)),
            !cond ==> self.log@ == old(self).log@,
            cond ==> fully_closed(self.log@),
            cond ==> self.at_boundary(),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        proof { if cond { lemma_seg_close(l, label, self.c@); } }
        self.log = Ghost(if cond { l.push(GEntry::Close(label)) } else { l });
        proof {
            if cond {
                crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Close(label)); }
                if routed(l) { lemma_routed_push_close(l, label); }
            }
        }
    }

    /// [A8] `wire_ok` after one wire push of a two-component message (a
    /// heartbeat response carrying a read context) whose two `Send`s the
    /// log already holds.
    pub proof fn lemma_wire_ok_send2(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            self.msgs@ == pre.msgs@.push(x),
            self.log@.len() >= pre.log@.len(),
            self.log@.take(pre.log@.len() as int) == pre.log@,
            pre.prs.conf == self.prs.conf,
            pre.universe == self.universe,
            modeled_msg_type(x.msg_type),
            msg_view_count(x) == 2,
            x.from == self.r.id,
            comp_recorded_in(self.log@, self.universe(), x, 0),
            comp_recorded_in(self.log@, self.universe(), x, 1),
        ensures
            self.wire_ok(),
    {
        let w = raft_wire(self.universe());
        assert(comps_recorded_in(self.log@, self.universe(), x, 0));
        assert(comps_recorded_in(self.log@, self.universe(), x, 1));
        assert(comps_recorded_in(self.log@, self.universe(), x, 2));
        lemma_comps_recorded_iff(self.log@, self.universe(), x, 2);
        lemma_wire_ok_iff(pre.log@, self.universe(), pre.msgs@, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_queue::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(pre.log@, self.log@, w, pre.msgs@, x, self.r.id);
        lemma_wire_ok_iff(self.log@, self.universe(), self.msgs@, self.r.id);
    }

    /// `wire_ok` after one wire push followed by its `ghost_send`.
    pub proof fn lemma_wire_ok_send(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            self.msgs@ == pre.msgs@.push(x),
            self.log@ == pre.log@.push(GEntry::Send(rank(self.universe(), x.to), msg_view(self.universe(), x))),
            pre.prs.conf == self.prs.conf,
            pre.universe == self.universe,
            modeled_msg_type(x.msg_type),
            msg_view_count(x) == 1, // [A7-5] one component (a response, a vote)
            x.from == self.r.id,
        ensures
            self.wire_ok(),
    {
        let w = raft_wire(self.universe());
        assert(msg_view_at(self.universe(), x, 0) == msg_view(self.universe(), x));
        lemma_wire_ok_iff(pre.log@, self.universe(), pre.msgs@, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_send::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(pre.log@, w, pre.msgs@, x, rank(self.universe(), x.to), self.r.id);
        lemma_wire_ok_iff(self.log@, self.universe(), self.msgs@, self.r.id);
    }

    /// `wire_ok` after one wire push that copies a `Send` already in the log
    /// (rule E1: the RequestVote broadcast, one semantic send).
    pub proof fn lemma_wire_ok_copy(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            pre.log@ == self.log@,
            pre.prs.conf == self.prs.conf,
            pre.universe == self.universe,
            self.msgs@ == pre.msgs@.push(x),
            modeled_msg_type(x.msg_type),
            x.from == self.r.id,
            self.wire_recorded(x),
        ensures
            self.wire_ok(),
    {
        let w = raft_wire(self.universe());
        assert(self.log@.take(pre.log@.len() as int) =~= pre.log@);
        lemma_comps_recorded_iff(self.log@, self.universe(), x, msg_view_count(x));
        lemma_wire_ok_iff(pre.log@, self.universe(), pre.msgs@, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_queue::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(pre.log@, self.log@, w, pre.msgs@, x, self.r.id);
        lemma_wire_ok_iff(self.log@, self.universe(), self.msgs@, self.r.id);
    }

    /// [A7-1] `wire_ok` after one wire push of an unmodeled type: E1 asks
    /// nothing of it (zero semantic sends), the log need not move.
    pub proof fn lemma_wire_ok_unmodeled(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            pre.log@ == self.log@,
            pre.prs.conf == self.prs.conf,
            pre.universe == self.universe,
            self.msgs@ == pre.msgs@.push(x),
            !modeled_msg_type(x.msg_type),
        ensures
            self.wire_ok(),
    {
        let w = raft_wire(self.universe());
        assert(self.log@.take(pre.log@.len() as int) =~= pre.log@);
        lemma_wire_ok_iff(pre.log@, self.universe(), pre.msgs@, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_queue::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(pre.log@, self.log@, w, pre.msgs@, x, self.r.id);
        lemma_wire_ok_iff(self.log@, self.universe(), self.msgs@, self.r.id);
    }

    /// [A9-2] The match view only shrinks under a change log: an entry the log
    /// leaves alone keeps its value, a fresh one is at 0 (outside the view), a
    /// removed one is gone.
    pub proof fn lemma_match_view_shrunk_by_changes(pre: &Raft<T>, post: &Raft<T>, cs: Seq<(u64, MapChangeType)>, li: u64)
        requires
            post.r.id == pre.r.id,
            post.universe == pre.universe,
            crate::ports::raftrs::tracker::changes_shape(pre.prs.progress@, post.prs.progress@, cs, li),
        ensures match_shrunk(post.match_view(), pre.match_view()),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let u = pre.universe();
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            pre.match_view().dom().contains(k) && post.match_view()[k] == pre.match_view()[k] by {
            let id = unrank_key(u)(k);
            assert(post.match_ids().contains(id));
            assert(post.prs.progress@.contains_key(id) && id != post.r.id && post.prs.progress@[id].matched > 0);
            match crate::ports::raftrs::tracker::last_map_change(cs, id) {
                Some(MapChangeType::Add) => { assert(fresh_progress_ok(post.prs.progress@[id], li)); assert(false); }
                Some(MapChangeType::Remove) => { assert(false); }
                None => {
                    assert(post.prs.progress@[id] == pre.prs.progress@[id]);
                    assert(pre.match_ids().contains(id));
                }
            }
        }
    }

    /// The match view after a follower's matched position rises to `n > 0`.
    pub proof fn lemma_match_view_update(pre: &Raft<T>, post: &Raft<T>, id: u64, n: u64)
        requires
            post.r.id == pre.r.id,
            post.universe == pre.universe,
            id != pre.r.id,
            pre.prs.progress@.dom().subset_of(pre.universe()),
            pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, post.prs.progress@[id]),
            post.prs.progress@[id].matched == n,
            n > 0,
            post.prs.conf == pre.prs.conf,
        ensures
            post.match_view() == pre.match_view().insert(rank(pre.universe(), id) as u64, n),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let voters = pre.universe();
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert(post.match_ids() =~= pre.match_ids().insert(id));
        let f = rank_key(voters);
        let g = unrank_key(voters);
        assert(voters.contains(id));
        lemma_rank_key(voters, id);
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            post.match_view()[k] == pre.match_view().insert(f(id), n)[k] by {
            let x = g(k);
            assert(post.match_ids().contains(x));
            if x == id {
                assert(k == f(id));
            } else {
                assert(pre.match_ids().contains(x));
                assert(pre.match_view().dom().contains(k));
            }
        }
        assert(post.match_view() =~= pre.match_view().insert(f(id), n));
    }

    /// [A9] The match view reads the progress map only (with the id and the universe).
    pub proof fn lemma_match_view_same_progress(pre: &Raft<T>, post: &Raft<T>)
        requires post.r.id == pre.r.id, post.universe == pre.universe, post.prs.progress@ == pre.prs.progress@,
        ensures post.match_view() == pre.match_view(),
    {
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.match_view() =~= pre.match_view());
    }

    /// [A9+] Flow control: `post` differs from `pre` at most in the in-flight
    /// buffers (`Progress::ins`), which no view or invariant reads.
    pub open spec fn ins_only(pre: &Raft<T>, post: &Raft<T>) -> bool {
        &&& post.prs.progress@.dom() == pre.prs.progress@.dom()
        &&& forall|id: u64| #[trigger] pre.prs.progress@.contains_key(id) ==>
                post.prs.progress@[id] == (crate::ports::raftrs::Progress { ins: post.prs.progress@[id].ins, ..pre.prs.progress@[id] })
        &&& post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs })
        &&& post.r == pre.r && post.msgs == pre.msgs && post.log == pre.log
        &&& post.c == pre.c && post.universe == pre.universe
        &&& post.votes_g() == pre.votes_g() && post.match_g() == pre.match_g() && post.next_g() == pre.next_g()
        &&& post.served_g() == pre.served_g() && post.conf_g() == pre.conf_g()
    }

    pub proof fn lemma_ins_only_refl(s: &Raft<T>)
        ensures Self::ins_only(s, s),
    {
    }

    pub proof fn lemma_ins_only_trans(a: &Raft<T>, b: &Raft<T>, c: &Raft<T>)
        requires Self::ins_only(a, b), Self::ins_only(b, c),
        ensures Self::ins_only(a, c),
    {
        assert forall|id: u64| #[trigger] a.prs.progress@.contains_key(id) implies
            c.prs.progress@[id] == (crate::ports::raftrs::Progress { ins: c.prs.progress@[id].ins, ..a.prs.progress@[id] }) by {
            assert(b.prs.progress@.contains_key(id));
        }
    }

    /// [A9+] One progress's in-flight buffer replaced (by a well-formed one):
    /// every invariant is kept.
    pub proof fn lemma_ins_only(pre: &Raft<T>, post: &Raft<T>, id: u64)
        requires
            pre.inv(),
            pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, post.prs.progress@[id]),
            post.prs.progress@[id] == (crate::ports::raftrs::Progress { ins: post.prs.progress@[id].ins, ..pre.prs.progress@[id] }),
            post.prs.progress@[id].ins.wf(),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.r == pre.r, post.msgs == pre.msgs, post.log == pre.log,
            post.c == pre.c, post.universe == pre.universe,
            post.votes_g() == pre.votes_g(), post.match_g() == pre.match_g(), post.next_g() == pre.next_g(),
            post.served_g() == pre.served_g(), post.conf_g() == pre.conf_g(), // [A11]
        ensures post.inv(), Self::ins_only(pre, post),
    {
        crate::ports::raftrs::ProgressTracker::lemma_wf_insert(pre.prs, post.prs, id, post.prs.progress@[id]);
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert forall|x: u64| #[trigger] pre.prs.progress@.contains_key(x) implies
            post.prs.progress@[x] == (crate::ports::raftrs::Progress { ins: post.prs.progress@[x].ins, ..pre.prs.progress@[x] }) by {
            if x != id { assert(post.prs.progress@[x] == pre.prs.progress@[x]); }
        }
        Self::lemma_match_view_same(pre, post);
        assert(post.votes_view() == pre.votes_view());
        assert(post.reads_view() == pre.reads_view());
        assert(post.state_view() == pre.state_view());
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.role_inv());
        assert(post.wire_ok());
    }

    /// [A9] Dropping a node's progress drops its entry from the match view.
    pub proof fn lemma_match_view_remove(pre: &Raft<T>, post: &Raft<T>, id: u64)
        requires
            post.r.id == pre.r.id,
            post.universe == pre.universe,
            id != pre.r.id,
            pre.prs.progress@.dom().subset_of(pre.universe()),
            pre.universe().contains(id),
            post.prs.progress@ == pre.prs.progress@.remove(id),
        ensures
            post.match_view() == pre.match_view().remove(rank(pre.universe(), id) as u64),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let u = pre.universe();
        let f = rank_key(u);
        let g = unrank_key(u);
        assert(post.match_ids() =~= pre.match_ids().remove(id));
        lemma_rank_key(u, id);
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            pre.match_view().remove(f(id)).dom().contains(k) && post.match_view()[k] == pre.match_view()[k] by {
            let x = g(k);
            assert(post.match_ids().contains(x));
            assert(x != id);
            assert(pre.match_ids().contains(x));
            assert(pre.match_view().dom().contains(k));
            assert(u.contains(x));
            lemma_rank_key(u, x);
            lemma_rank_injective(u, x, id);
            assert(k != f(id));
        }
        assert forall|k: u64| #[trigger] pre.match_view().remove(f(id)).dom().contains(k) implies
            post.match_view().dom().contains(k) by {
            let x = g(k);
            assert(pre.match_ids().contains(x));
            assert(u.contains(x));
            lemma_rank_key(u, x);
            assert(x != id);
            assert(post.match_ids().contains(x));
        }
        assert(post.match_view() =~= pre.match_view().remove(f(id)));
    }

    /// [A9] A fresh progress (matched 0) for a node the tracker did not hold
    /// leaves the match view as it was.
    pub proof fn lemma_match_view_add_fresh(pre: &Raft<T>, post: &Raft<T>, id: u64)
        requires
            post.r.id == pre.r.id,
            post.universe == pre.universe,
            !pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, post.prs.progress@[id]),
            post.prs.progress@[id].matched == 0,
        ensures
            post.match_view() == pre.match_view(),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        assert(post.match_ids() =~= pre.match_ids());
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            post.match_view()[k] == pre.match_view()[k] by {
            let x = unrank_key(post.universe())(k);
            assert(post.match_ids().contains(x));
            assert(x != id);
        }
        assert(post.match_view() =~= pre.match_view());
    }

    /// The spec's replicators from the tracker's quorum witness: a set of voters
    /// of one half of the configuration whose matched position reaches `idx`
    /// (the leader itself counts regardless), a majority of that half, puts a
    /// majority of the half's view into `replicator_set`.
    pub proof fn lemma_replicators_majority_of(&self, half: Set<u64>, w: Set<u64>, idx: int)
        requires
            self.gate_base(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            idx > 0,
            half.subset_of(self.all_voters()),
            w.subset_of(half),
            w.len() >= half.len() / 2 + 1,
            forall|v: u64| #[trigger] w.contains(v) ==> self.prs.progress@.contains_key(v) && self.prs.progress@[v].matched >= idx,
        ensures
            majority_of(replicator_set(self.state_view(), self.c@, idx), idx_view(self.universe(), half)),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let s = self.state_view();
        let c = self.c@;
        let u = self.universe();
        let all = self.all_voters();
        assert(all.subset_of(u));
        assert(half.subset_of(u));
        assert(w.subset_of(u));
        let wi = idx_view(u, w);
        let hv = idx_view(u, half);
        lemma_idx_view_len(u, w);
        lemma_idx_view_len(u, half);
        self.lemma_voters_of_view();
        assert(voters_of(s) == idx_view(u, all));
        // [A9] the replicators are counted over the applied configuration (both halves)
        let counted = replicator_set(s, c, idx);
        assert(wi.subset_of(counted.intersect(hv))) by {
            assert forall|x: int| #[trigger] wi.contains(x) implies counted.intersect(hv).contains(x) by {
                let v = choose|v: u64| #[trigger] w.contains(v) && x == rank(u, v);
                assert(half.contains(v));
                assert(all.contains(v));
                assert(voters_of(s).contains(x));
                assert(hv.contains(x));
                lemma_rank_bounds(u, v);
                if v != self.r.id {
                    assert(self.match_ids().contains(v));
                    lemma_rank_key(u, v);
                    assert(self.match_view().dom().contains(rank_key(u)(v)));
                    assert(self.match_view()[rank_key(u)(v)] == self.prs.progress@[v].matched);
                }
                assert(counted.contains(x));
            }
        }
        vstd::set_lib::lemma_len_subset(wi, counted.intersect(hv));
        assert(majority(hv) == half.len() / 2 + 1);
    }

    /// [A9-2] The tracker's commit witnesses for both halves give the spec's
    /// commit quorum: `maximal_committed_index`'s answer is committed by a quorum
    /// of the applied configuration.
    pub proof fn lemma_commit_quorum(&self, idx: u64)
        requires
            self.gate_base(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            idx > 0,
            crate::ports::raftrs::ProgressTracker::committed_witness(self.voters(), self.prs.progress@, idx),
            crate::ports::raftrs::ProgressTracker::committed_witness(self.prs.conf.voters.outgoing_view(), self.prs.progress@, idx),
        ensures commit_quorum_ok(self.state_view(), self.c@, idx as int),
    {
        let inc = self.voters();
        let out = self.prs.conf.voters.outgoing_view();
        assert(inc.len() > 0);
        let w = choose|w: Set<u64>| #[trigger] w.subset_of(inc) && w.len() >= inc.len() / 2 + 1
            && forall|v: u64| #[trigger] w.contains(v) ==> (idx > 0 ==> self.prs.progress@.contains_key(v) && self.prs.progress@[v].matched >= idx);
        assert(inc.subset_of(self.all_voters()));
        self.lemma_replicators_majority_of(inc, w, idx as int);
        self.lemma_stable_iff();
        if out.len() == 0 {
            out.lemma_len0_is_empty();
        } else {
            let w2 = choose|w: Set<u64>| #[trigger] w.subset_of(out) && w.len() >= out.len() / 2 + 1
                && forall|v: u64| #[trigger] w.contains(v) ==> (idx > 0 ==> self.prs.progress@.contains_key(v) && self.prs.progress@[v].matched >= idx);
            assert(out.subset_of(self.all_voters()));
            self.lemma_replicators_majority_of(out, w2, idx as int);
        }
    }

    /// The follower's answer to an append at its term closes the action the
    /// label names: `RaftLog::maybe_append`'s functional contract, read on α,
    /// is exactly LFollowerAppendEntries (accept) or LRejectAppendEntries.
    pub proof fn lemma_follower_append_action(
        &self, s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, m: Message,
        accepted: bool, label: ActionLabel, sent: Seq<LRaftMessage>,
    )
        requires
            rl0.wf(), rl0.spec_last_index() >= 0,
            self.r.raft_log.wf(),
            rl0.universe@ == self.universe(), self.r.raft_log.universe@ == self.universe(), // [A9]
            s0.log == rl0.log_view_over(s0.log),
            s0.commit_index == rl0.committed as int,
            s0.current_term == m.term as int,
            s0.role is Follower,
            // [A8] a follower's read state is empty (role_inv): the accept keeps it so
            s0.pending_reads == Seq::<LReadReq>::empty(),
            s0.served_ctxs == Set::<int>::empty(),
            self.c@.my_id == rank(self.universe(), self.r.id),
            m.msg_type == MessageType::MsgAppend,
            crate::ports::raftrs::raft::append_msg_wf(m),
            accepted ==> m.entries@.len() <= 1, // [A7-5] a longer accept is decomposed (`ghost_accept_append`)
            m.index > 0 ==> m.log_term > 0,
            m.index == 0 ==> m.log_term == 0,
            m.index >= rl0.committed,
            // maybe_append's answer, and its contract instantiated at rl0 -> self.r.raft_log
            accepted == rl0.spec_match_term(m.index as int, m.log_term as int),
            !accepted ==> self.r.raft_log == rl0,
            accepted ==> ({
                let ents = m.entries@;
                let lni = m.index + ents.len();
                let to_commit = if m.commit < lni { m.commit as int } else { lni };
                exists|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict)
                    && self.r.raft_log.committed == (if to_commit > rl0.committed { to_commit } else { rl0.committed as int })
            }),
            replay(self.log@) == (if accepted {
                LState { log: self.r.raft_log.log_view_over(s0.log), commit_index: self.r.raft_log.committed as int, ..s0 }
            } else { s0 }),
            // [A7] an accepted entry-less append at prev 0 answers with index 0, which
            // reads as a refusal at 0 (msg_view): LRejectAppendEntries's fourth guard
            label == (if accepted && m.index + m.entries@.len() > 0 {
                ActionLabel::FollowerAppendEntries {
                    ae_term: m.term as int, ae_leader: rank(self.universe(), m.from), ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_entry_term: msg_view(self.universe(), m)->AppendEntries_entry_term,
                    ae_value: msg_view(self.universe(), m)->AppendEntries_value, ae_change: msg_view(self.universe(), m)->AppendEntries_entry_change, ae_has_entry: m.entries@.len() > 0,
                    ae_leader_commit: m.commit as int,
                }
            } else {
                ActionLabel::RejectAppendEntries {
                    ae_term: m.term as int, ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_has_entry: m.entries@.len() > 0,
                }
            }),
            sent == seq![LRaftMessage::AppendResponse {
                term: m.term as int, success: accepted && m.index + m.entries@.len() > 0,
                match_index: if accepted { m.index + m.entries@.len() } else { 0int },
                follower: self.c@.my_id,
                read_ctx: 0int,
            }],
        ensures
            action_holds(label, s0, replay(self.log@), self.c@, sent),
    {
        let idx = m.index as int;
        let lt = m.log_term as int;
        let ents = m.entries@;
        let last = rl0.spec_last_index();
        assert(s0.log.len() == last);
        assert(self.log_view() == self.r.raft_log.log_view_over(s0.log)); // [A14 H3] the replay's log is that view, a fixpoint
        let has_entry = ents.len() > 0;
        let et = msg_view(self.universe(), m)->AppendEntries_entry_term;
        let ev = msg_view(self.universe(), m)->AppendEntries_value;
        let ec = msg_view(self.universe(), m)->AppendEntries_entry_change;
        if accepted && idx + ents.len() == 0 {
            // prev 0, no entry: the log and the commit index are what they were
            let conflict = choose|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict);
            assert(conflict == 0);
            assert(self.log_view() == s0.log);
            assert(self.r.raft_log.committed == rl0.committed);
            assert(replay(self.log@) == s0);
            assert(LRejectAppendEntries(s0, replay(self.log@), self.c@, m.term as int, idx, lt, has_entry, sent));
        } else if accepted {
            let conflict = choose|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict);
            let lni = idx + ents.len();
            // prev_log_ok
            if idx > 0 {
                assert(1 <= idx <= last);
                assert(s0.log[idx - 1].term == rl0.spec_term_at(idx));
            }
            // the log after
            let e = LLogEntry { term: et, value: ev, change: ec };
            if !has_entry {
                assert(conflict == 0);
                assert(self.log_view() == s0.log);
            } else {
                assert(ents[0].index == idx + 1);
                assert(et == ents[0].term as int);
                assert(ev == entry_value(ents[0]));
                assert(ec == entry_change(self.universe(), ents[0]));
                if idx == last {
                    assert(conflict != 0) by {
                        if conflict == 0 {
                            assert(rl0.spec_match_term(idx + 1, ents[0].term as int));
                        }
                    }
                    assert(conflict == idx + 1);
                    assert(self.log_view() =~= s0.log.push(e)) by {
                        assert(s0.log.take(idx) =~= s0.log);
                        assert(ents_view(self.universe(), ents.skip(0)) =~= seq![e]);
                    }
                } else if s0.log[idx].term == et {
                    assert(conflict == 0) by {
                        if conflict != 0 {
                            assert(conflict == idx + 1);
                            assert(!rl0.spec_match_term(conflict, ents[0].term as int));
                            assert(rl0.spec_term_at(idx + 1) == s0.log[idx].term);
                        }
                    }
                    assert(self.log_view() == s0.log);
                } else {
                    assert(conflict != 0) by {
                        if conflict == 0 {
                            assert(rl0.spec_match_term(idx + 1, ents[0].term as int));
                            assert(rl0.spec_term_at(idx + 1) == s0.log[idx].term);
                        }
                    }
                    assert(conflict == idx + 1);
                    assert(idx >= rl0.committed);
                    assert(self.log_view() =~= s0.log.take(idx).push(e)) by {
                        assert(ents_view(self.universe(), ents.skip(0)) =~= seq![e]);
                    }
                }
            }
            assert(ae_log_after(s0, idx, et, ev, ec, has_entry) == self.log_view());
            assert(ae_commit_after(s0, m.commit as int, lni) == self.r.raft_log.committed as int);
            assert(step_down_if_needed(s0, m.term as int) == s0);
            assert(LFollowerAppendEntries(s0, replay(self.log@), self.c@, m.term as int, rank(self.universe(), m.from), idx, lt,
                et, ev, ec, has_entry, m.commit as int, sent));
        } else {
            assert(!rl0.spec_match_term(idx, lt));
            assert(idx != 0);
            if 1 <= idx <= last {
                assert(s0.log[idx - 1].term == rl0.spec_term_at(idx));
                assert(!prev_log_ok(s0, idx, lt));
            } else {
                assert(idx > last);
                assert(!prev_log_ok(s0, idx, lt));
            }
            assert(LRejectAppendEntries(s0, replay(self.log@), self.c@, m.term as int, idx, lt, has_entry, sent));
        }
    }

    /// Ends a message group that turned out to be a no-op: if the log is
    /// exactly `l0` plus a dangling opener, the opener is rolled back
    /// (the message was ignored); a closed log is left as it is.
    pub fn settle(&mut self, Ghost(l0): Ghost<Seq<GEntry>>)
        requires
            log_inv(l0, old(self).c@),
            log_wf(l0),
            routed(l0),
            fully_closed(l0),
            dangling_opener(old(self).log@, l0) || fully_closed(old(self).log@),
            old(self).inv_mid(),
        ensures
            self.inv(),
            ghost_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
            self.log@ == old(self).log@ || self.log@ == l0
                || self.log@ == old(self).log@.push(GEntry::Close(ActionLabel::TakeReadAnswer)), // [A13 F2]
    {
        // [A13 F2] a read answer's receipt is never rolled back: it may witness a read
        // output (a follower's `ReadState`), so it closes as LTakeReadAnswer (a stutter)
        let ghost take = dangling_opener(self.log@, l0) && crate::ports::raftrs::outputs::is_read_answer(self.log@.last());
        proof {
            if take {
                let l = self.log@;
                lemma_seg_open(l0, l.last(), self.c@);
                assert(l == l0.push(l.last()));
                assert(LTakeReadAnswer(seg_state(l), replay(l), self.c@, seg_sends(l)));
                self.lemma_seg_dsts_ok_no_sends(ActionLabel::TakeReadAnswer);
            }
        }
        self.close_seg_if(Ghost(take), Ghost(ActionLabel::TakeReadAnswer));
        let ghost l = self.log@;
        self.log = Ghost(if dangling_opener(l, l0) { l0 } else { l });
        proof { if dangling_opener(l, l0) { crate::ports::raftrs::certs::lemma_certs_drop_opener(self.c@, self.universe(), l0, l); crate::ports::raftrs::certs::lemma_marks_kept_drop_opener(l0, l); } } // [A11, A14 H2]
        proof {
            if dangling_opener(l, l0) {
                crate::protocol::Raft::ghost_log::lemma_replay_push_passive(l0, l.last());
                assert(replay(l) == replay(l0));
                assert(l.take(l0.len() as int) =~= l0);
                self.lemma_wire_ok_prefix(l0, l, self.msgs@, self.r.id);
                crate::ports::raftrs::outputs::lemma_read_outs_drop_opener(self.r.read_states@, l0, l); // [A13 F2]
            }
        }
    }

    /// `wire_ok`'s send witnesses survive when the log only lost a trailing
    /// opener (or, read the other way, grew).
    pub proof fn lemma_wire_ok_prefix(&self, short: Seq<GEntry>, long: Seq<GEntry>, msgs: Seq<Message>, id: u64)
        requires
            short.len() <= long.len(),
            long.take(short.len() as int) == short,
            is_opener(long.last()) || short == long,
            long.len() == short.len() + 1 || short == long,
            forall|i: int| 0 <= i < msgs.len() ==> self.wire_msg_ok_in(long, #[trigger] msgs[i]),
        ensures
            forall|i: int| 0 <= i < msgs.len() ==> self.wire_msg_ok_in(short, #[trigger] msgs[i]),
    {
        let w = raft_wire(self.universe());
        lemma_wire_ok_iff(long, self.universe(), msgs, self.r.id);
        crate::protocol::ghost_log_wire::lemma_wire_ok_drop_opener::<crate::protocol::Raft::ghost_log::RaftP, RaftWire>(short, long, w, msgs, self.r.id);
        lemma_wire_ok_iff(short, self.universe(), msgs, self.r.id);
    }

    /// Emission (rule E1) for the leader's own sends: every message queued
    /// since `n0` is one `LSendAppendEntries` segment of its own, opened by a
    /// Tick. Used right after a `RaftCore` sender returns.
    pub fn ghost_emit(&mut self, Ghost(pre): Ghost<Raft<T>>)
        requires
            old(self).inv_but_wire(),
            old(self).r.state == StateRole::Leader,
            pre.wire_ok(),
            pre.log@ == old(self).log@,
            pre.r.id == old(self).r.id,
            pre.prs.conf == old(self).prs.conf,
            pre.universe == old(self).universe,
            old(self).msgs@.len() >= pre.msgs@.len(),
            old(self).msgs@.take(pre.msgs@.len() as int) == pre.msgs@,
            forall|i: int| pre.msgs@.len() <= i < old(self).msgs@.len() ==> old(self).leader_send_ok(#[trigger] old(self).msgs@[i]),
        ensures
            self.inv(),
            ghost_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost ms = self.msgs@;
        let ghost n0 = pre.msgs@.len() as int;
        let ghost voters = self.universe();
        proof { self.lemma_emit(l, ms, n0, ms.len() as int); } // [A14 H1] before the log changes: `role_inv` reads its replay
        self.log = Ghost(emit_log(voters, l, ms, n0, ms.len() as int));
        proof {
            assert(log_grows(l, self.log@)); // [A11]
            lemma_emit_log_no_marks(voters, l, ms, n0, ms.len() as int);
            crate::ports::raftrs::certs::lemma_certs_grow(self.c@, self.universe(), l, self.log@);
            crate::ports::raftrs::certs::lemma_marks_kept_grow(l, self.log@);
            assert(crate::ports::raftrs::outputs::openers_at_boundaries(self.log@)); // [A13 F2] W1 of `log_wf`
            crate::ports::raftrs::outputs::lemma_read_outs_grow(self.r.read_states@, l, self.log@); // [A13 F2]
            let e = self.log@;
            assert forall|i: int| 0 <= i < ms.len() implies self.wire_msg_ok(#[trigger] ms[i]) by {
                let m = ms[i];
                if i < n0 && modeled_msg_type(m.msg_type) {
                    assert(ms.take(n0)[i] == ms[i]);
                    assert(pre.msgs@[i] == m);
                    assert(pre.wire_msg_ok(m));
                    assert(pre.wire_recorded(m));
                    lemma_comps_recorded_prefix(l, e, voters, m, msg_view_count(m));
                } else if i >= n0 {
                    assert forall|j: int| 0 <= j < msg_view_count(m) implies #[trigger] comp_recorded_in(e, voters, m, j) by {}
                    lemma_comps_recorded_of_forall(e, voters, m, msg_view_count(m));
                }
            }
        }
    }

    /// [A7-5 BR2] Record an accepted append. One entry or none: the two writes
    /// (`ghost_set` twice), the group stays open for the caller's response and
    /// close. Two or more entries: the open group (its Recv is the log's last
    /// entry) becomes the k groups of the components, one spec step per entry,
    /// replayed from `maybe_append`'s one write, all closed; the caller then
    /// sends the last component's response, whose Send is already recorded
    /// (`lemma_wire_ok_copy`).
    pub fn ghost_accept_append(&mut self, Ghost(s0): Ghost<LState>, Ghost(rl0): Ghost<crate::ports::raftrs::raft_log::RaftLog<T>>,
        Ghost(conflict): Ghost<int>, m: &Message)
        requires
            // `inv_mid` less `coupled`: the exec write has happened, the log has not caught up
            old(self).wf(), old(self).gate(), old(self).c_bound(), old(self).role_inv(), old(self).wire_ok(),
            log_inv(old(self).log@, old(self).c@), log_wf(old(self).log@), routed(old(self).log@),
            old(self).certs_ok(), // [A11]
            old(self).read_outs_ok(), // [A13 F2]
            old(self).at_boundary(),
            seg_trigger(old(self).log@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), *m))),
            old(self).r.state == StateRole::Follower,
            rl0.universe@ == old(self).universe(), // [A9]
            m.msg_type == MessageType::MsgAppend,
            crate::ports::raftrs::raft::append_msg_wf(*m),
            m.index > 0 ==> m.log_term > 0,
            m.index == 0 ==> m.log_term == 0,
            m.term == old(self).r.term,
            m.from != old(self).r.id,
            s0 == replay(old(self).log@),
            // the view before the write: the log and commit were `rl0`'s, the rest is as now
            s0 == (LState { log: rl0.log_view_over(s0.log), commit_index: rl0.committed as int, ..old(self).state_view() }),
            rl0.wf(), rl0.spec_last_index() >= 0,
            s0.log == rl0.log_view_over(s0.log), s0.commit_index == rl0.committed as int,
            m.index >= rl0.committed,
            rl0.spec_match_term(m.index as int, m.log_term as int),
            append_conflict(rl0, old(self).r.raft_log, *m, conflict),
            old(self).r.raft_log.committed as int == ({
                let lni = m.index + m.entries@.len();
                let to_commit = if m.commit < lni { m.commit as int } else { lni };
                if to_commit > rl0.committed { to_commit } else { rl0.committed as int }
            }),
        ensures
            ghost_frame(old(self), self),
            self.inv_mid(),
            self.coupled(),
            self.log@.len() >= old(self).log@.len(),
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            m.entries@.len() >= 2 ==> self.inv()
                && exists|t: int| 0 <= t < self.log@.len()
                    && self.log@[t] == GEntry::Send(rank(self.universe(), m.from), append_resp(self.c@.my_id, *m, m.entries@.len() - 1)),
            m.entries@.len() <= 1 ==> self.log@ == old(self).log@
                .push(GEntry::Set(LogField::RaftLog, LogValue::VLog(self.r.raft_log.log_view_over(s0.log))))
                .push(GEntry::Set(LogField::CommitIndex, LogValue::VInt(self.r.raft_log.committed as int)))
                && replay(self.log@) == (LState { log: self.r.raft_log.log_view_over(s0.log), commit_index: self.r.raft_log.committed as int, ..s0 })
                && seg_state(self.log@) == seg_state(old(self).log@)
                && seg_sends(self.log@) == seg_sends(old(self).log@)
                && seg_trigger(self.log@) == seg_trigger(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost voters = self.universe();
        let ghost src = rank(voters, m.from);
        let ghost k = m.entries@.len() as int;
        let ghost my_id = self.c@.my_id;
        let ghost e_log = GEntry::Set(LogField::RaftLog, LogValue::VLog(self.r.raft_log.log_view_over(s0.log)));
        let ghost e_ci = GEntry::Set(LogField::CommitIndex, LogValue::VInt(self.r.raft_log.committed as int));
        proof {
            assert(s0.current_term == m.term as int);
            assert(s0.role is Follower);
            // [A8] a follower's read state is empty (role_inv)
            assert(s0.pending_reads =~= Seq::<LReadReq>::empty());
            assert(s0.served_ctxs == Set::<int>::empty());
            if k >= 2 {
                lemma_append_decomposition_final(s0, rl0, self.r.raft_log, voters, *m, conflict);
                assert(msg_view_at(voters, *m, 0) == msg_view(voters, *m));
                assert(seg_state(l) == s0);
                lemma_append_groups(voters, my_id, src, l, s0, *m, k, self.c@);
            } else {
                lemma_seg_set(l, LogField::RaftLog, LogValue::VLog(self.r.raft_log.log_view_over(s0.log)), self.c@);
                lemma_routed_push_non_close(l, e_log);
                lemma_seg_set(l.push(e_log), LogField::CommitIndex, LogValue::VInt(self.r.raft_log.committed as int), self.c@);
                lemma_routed_push_non_close(l.push(e_log), e_ci);
                assert(l.push(e_log).push(e_ci).take(l.len() as int) =~= l);
            }
        }
        self.log = Ghost(if k >= 2 { append_groups(voters, my_id, src, l, s0, *m, k) } else { l.push(e_log).push(e_ci) });
        proof {
            let e = self.log@;
            assert(log_grows(l, e)); // [A11]
            if k >= 2 { lemma_append_groups_no_marks(voters, my_id, src, l, s0, *m, k); } else {
                assert forall|t: int| l.len() <= t < e.len() implies !crate::ports::raftrs::certs::is_ready_mark(#[trigger] e[t]) by {
                    if t == l.len() { assert(e[t] == e_log); } else { assert(e[t] == e_ci); }
                }
            }
            crate::ports::raftrs::certs::lemma_certs_grow(self.c@, self.universe(), l, e);
            crate::ports::raftrs::certs::lemma_marks_kept_grow(l, e);
            assert(log_wf(e));
            assert(crate::ports::raftrs::outputs::openers_at_boundaries(e)); // [A13 F2] W1 of `log_wf`
            crate::ports::raftrs::outputs::lemma_read_outs_grow(self.r.read_states@, l, e); // [A13 F2]
            if k >= 2 {
                assert(replay(e) == append_state(s0, voters, *m, k));
            }
            assert(self.log_view() == self.r.raft_log.log_view_over(s0.log)); // [A14 H3] the view over the written view is the written view
            assert(self.state_view() == (LState { log: self.r.raft_log.log_view_over(s0.log), commit_index: self.r.raft_log.committed as int, ..s0 }));
            assert(self.coupled());
            assert(self.wire_ok()) by {
                assert forall|i: int| 0 <= i < self.msgs@.len() implies self.wire_msg_ok(#[trigger] self.msgs@[i]) by {
                    let x = self.msgs@[i];
                    if modeled_msg_type(x.msg_type) {
                        assert(old(self).wire_msg_ok(x));
                        lemma_comps_recorded_prefix(l, e, voters, x, msg_view_count(x));
                    }
                }
            }
        }
    }

    /// The induction behind `ghost_emit`.
    pub proof fn lemma_emit(&self, l: Seq<GEntry>, ms: Seq<Message>, lo: int, hi: int)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            replay(l) == self.state_view(),
            log_inv(l, self.c@), log_wf(l), routed(l), fully_closed(l),
            0 <= lo <= hi <= ms.len(),
            forall|i: int| lo <= i < hi ==> self.leader_send_ok(#[trigger] ms[i]),
        ensures
            log_inv(emit_log(self.universe(), l, ms, lo, hi), self.c@),
            log_wf(emit_log(self.universe(), l, ms, lo, hi)),
            routed(emit_log(self.universe(), l, ms, lo, hi)),
            fully_closed(emit_log(self.universe(), l, ms, lo, hi)),
            replay(emit_log(self.universe(), l, ms, lo, hi)) == replay(l),
            emit_log(self.universe(), l, ms, lo, hi).len() >= l.len(),
            emit_log(self.universe(), l, ms, lo, hi).take(l.len() as int) == l,
            forall|i: int, j: int| lo <= i < hi && 0 <= j < msg_view_count(ms[i]) ==>
                #[trigger] comp_recorded_in(emit_log(self.universe(), l, ms, lo, hi), self.universe(), ms[i], j),
        decreases hi - lo,
    {
        let voters = self.universe();
        if lo < hi {
            self.lemma_emit(l, ms, lo, hi - 1);
            let e0 = emit_log(voters, l, ms, lo, hi - 1);
            let m = ms[hi - 1];
            self.lemma_emit_msg(e0, m, msg_view_count(m));
            let e3 = emit_msg(voters, e0, m, msg_view_count(m));
            assert(e3 == emit_log(voters, l, ms, lo, hi));
            assert(e3.take(l.len() as int) =~= l) by {
                assert(e3.take(e0.len() as int) == e0);
                assert(e0.take(l.len() as int) == l);
                assert(e3.take(l.len() as int) =~= e3.take(e0.len() as int).take(l.len() as int));
            }
            assert forall|i: int, j: int| lo <= i < hi && 0 <= j < msg_view_count(ms[i]) implies
                #[trigger] comp_recorded_in(e3, voters, ms[i], j) by {
                if i < hi - 1 {
                    assert(comp_recorded_in(e0, voters, ms[i], j));
                    lemma_comp_recorded_prefix(e0, e3, voters, ms[i], j);
                }
            }
        } else {
            assert(l.take(l.len() as int) =~= l);
        }
    }

    /// [A7-5 BR1] The induction behind `emit_msg`: components `0..i` of one
    /// leader send, each its own (Tick, Send, Close) segment.
    pub proof fn lemma_emit_msg(&self, l: Seq<GEntry>, m: Message, i: int)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            replay(l) == self.state_view(),
            log_inv(l, self.c@), log_wf(l), routed(l), fully_closed(l),
            self.leader_send_ok(m),
            0 <= i <= msg_view_count(m),
        ensures
            log_inv(emit_msg(self.universe(), l, m, i), self.c@),
            log_wf(emit_msg(self.universe(), l, m, i)),
            routed(emit_msg(self.universe(), l, m, i)),
            fully_closed(emit_msg(self.universe(), l, m, i)),
            replay(emit_msg(self.universe(), l, m, i)) == replay(l),
            emit_msg(self.universe(), l, m, i).len() >= l.len(),
            emit_msg(self.universe(), l, m, i).take(l.len() as int) == l,
            forall|j: int| 0 <= j < i ==> #[trigger] comp_recorded_in(emit_msg(self.universe(), l, m, i), self.universe(), m, j),
        decreases i,
    {
        let voters = self.universe();
        if i > 0 {
            self.lemma_emit_msg(l, m, i - 1);
            let e0 = emit_msg(voters, l, m, i - 1);
            let j = i - 1;
            let dst = rank(voters, m.to);
            let v = msg_view_at(voters, m, j);
            let lbl = send_label_at(voters, m, j);
            let e1 = e0.push(GEntry::Tick);
            lemma_seg_open(e0, GEntry::Tick, self.c@);
            lemma_routed_push_non_close(e0, GEntry::Tick);
            let e2 = e1.push(GEntry::Send(dst, v));
            lemma_seg_send(e1, dst, v, self.c@);
            lemma_routed_push_non_close(e1, GEntry::Send(dst, v));
            self.lemma_leader_send_action_at(m, j);
            // the one send of the segment goes to the label's follower
            assert(seg_dsts_ok(e2, lbl)) by {
                assert(e2.drop_last() =~= e1);
                assert(e1.drop_last() =~= e0);
                assert(last_boundary(e2) == e0.len());
                assert forall|t: int| last_boundary(e2) <= t < e2.len() && (#[trigger] e2[t]) is Send implies
                    dst_ok(lbl, group_trigger(e2, e2.len() as int), e2[t]->Send_0) by {
                    if t == e0.len() { assert(e2[t] == GEntry::Tick); }
                    else { assert(t == e0.len() + 1); }
                }
            }
            lemma_seg_close(e2, lbl, self.c@);
            lemma_routed_push_close(e2, lbl);
            let e3 = e2.push(GEntry::Close(lbl));
            assert(e3 == emit_msg(voters, l, m, i));
            assert(e3.take(l.len() as int) =~= l);
            assert(e3.take(e0.len() as int) =~= e0);
            assert(e3[e2.len() - 1] == GEntry::Send(dst, v));
            assert forall|jj: int| 0 <= jj < i implies #[trigger] comp_recorded_in(e3, voters, m, jj) by {
                if jj < i - 1 {
                    assert(comp_recorded_in(e0, voters, m, jj));
                    lemma_comp_recorded_prefix(e0, e3, voters, m, jj);
                } else {
                    assert(e3[e2.len() - 1] == GEntry::Send(dst, msg_view_at(voters, m, jj)));
                }
            }
        } else {
            assert(l.take(l.len() as int) =~= l);
        }
    }

    /// [A7-5 BR1] Component `i` of a message `leader_send_ok` admits closes
    /// `LSendAppendEntries` on the state view: component 0 is the message's own
    /// view; a later component carries entry i at prev `index + i`, whose term
    /// is entry i-1's, all read off the leader's log.
    pub proof fn lemma_leader_send_action_at(&self, m: Message, i: int)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            self.leader_send_ok(m),
            0 <= i < msg_view_count(m),
        ensures
            action_holds(send_label_at(self.universe(), m, i), self.state_view(), self.state_view(), self.c@, seq![msg_view_at(self.universe(), m, i)]),
    {
        if i == 0 {
            self.lemma_leader_send_action(m);
        } else {
            let s = self.state_view();
            let c = self.c@;
            let rl = self.r.raft_log;
            let voters = self.universe();
            lemma_rank_bounds(voters, m.to);
            vstd::set_lib::lemma_int_range(0, voters.len() as int);
            assert(c.servers.contains(rank(voters, m.to)));
            assert(self.r.append_send_ok(m, m.to));
            assert(s.log.len() == rl.spec_last_index());
            let p = m.index + i;
            assert(m.entries@[i - 1].term as int == rl.spec_term_at(m.index + 1 + (i - 1)));
            assert(m.entries@[i].term as int == rl.spec_term_at(m.index + 1 + i));
            assert(m.entries@[i].data@ == rl.spec_data_at(m.index + 1 + i));
            rl.lemma_view_entry(self.base(), p); // [A14 H3] positions the leader holds
            rl.lemma_view_entry(self.base(), p + 1);
            assert(s.log[p - 1].term == rl.spec_term_at(p));
            assert(s.log[p].term == rl.spec_term_at(p + 1));
            assert(m.entries@[i].entry_type == rl.spec_type_at(m.index + 1 + i));
            assert(s.log[p].value == entry_value_view(rl.spec_type_at(p + 1), rl.spec_data_at(p + 1)));
            assert(s.log[p].change == change_view(voters, rl.spec_type_at(p + 1), rl.spec_data_at(p + 1)));
            assert(ae_payload_ok(s, m.entries@[i].term as int, entry_value(m.entries@[i]), entry_change(voters, m.entries@[i]), p, m.entries@[i - 1].term as int, true));
            assert(seq![msg_view_at(voters, m, i)] =~= seq![LRaftMessage::AppendEntries {
                term: s.current_term,
                leader: c.my_id,
                prev_index: p,
                prev_term: m.entries@[i - 1].term as int,
                entry_term: m.entries@[i].term as int,
                value: entry_value(m.entries@[i]),
                entry_change: entry_change(voters, m.entries@[i]),
                has_entry: true,
                leader_commit: m.commit as int,
                read_ctx: 0int,
            }]);
        }
    }

    /// A message `leader_send_ok` admits closes `LSendAppendEntries` on the
    /// state view, with itself as the one sent packet and no state change.
    pub proof fn lemma_leader_send_action(&self, m: Message)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            self.leader_send_ok(m),
        ensures
            action_holds(send_label(self.universe(), m), self.state_view(), self.state_view(), self.c@, seq![msg_view(self.universe(), m)]),
    {
        let s = self.state_view();
        let c = self.c@;
        let rl = self.r.raft_log;
        let voters = self.universe();
        lemma_rank_bounds(voters, m.to);
        vstd::set_lib::lemma_int_range(0, voters.len() as int);
        assert(c.servers.contains(rank(voters, m.to)));
        assert(s.log.len() == rl.spec_last_index());
        if self.r.snapshot_send_ok(m, m.to, self.base()) {
            // [A10] LSendSnapshot: a committed position of the leader's log, that entry's
            // term, and the prefix up to it (the ghost the snapshot carries)
            let sn = m.snapshot.unwrap();
            let index = sn.spec_metadata().index as int;
            assert(1 <= index <= s.commit_index && index <= s.log.len());
            assert(s.log.take(index) == sn.prefix@);
            assert(s.log[index - 1] == sn.prefix@[index - 1]); // [A14 H3] the prefix's last term is the snapshot's, the store's at that position
            assert(s.log[index - 1].term == rl.spec_term_at(index));
            assert(rank(voters, m.to) != c.my_id) by { lemma_rank_injective(voters, m.to, self.r.id); }
            assert(seq![msg_view(voters, m)] =~= seq![LRaftMessage::Snapshot {
                term: s.current_term, index, snap_term: s.log[index - 1].term, prefix: s.log.take(index),
            }]);
            assert(LSendSnapshot(s, s, c, rank(voters, m.to), index, seq![msg_view(voters, m)]));
            return;
        }
        if self.r.append_send_ok(m, m.to) {
            if m.index > 0 { rl.lemma_view_term(self.base(), m.index as int); } // [A14 H3] a position whose term the leader knows
            assert(m.index > 0 ==> s.log[m.index - 1].term == rl.spec_term_at(m.index as int));
            if m.entries@.len() >= 1 {
                rl.lemma_view_entry(self.base(), m.index + 1); // [A14 H3] an entry the leader holds
                assert(m.entries@[0].term as int == rl.spec_term_at(m.index + 1 + 0));
                assert(m.entries@[0].data@ == rl.spec_data_at(m.index + 1 + 0));
                assert(s.log[m.index as int].term == rl.spec_term_at(m.index + 1));
                assert(m.entries@[0].entry_type == rl.spec_type_at(m.index + 1 + 0));
                assert(s.log[m.index as int].value == entry_value_view(rl.spec_type_at(m.index + 1), rl.spec_data_at(m.index + 1)));
                assert(s.log[m.index as int].change == change_view(voters, rl.spec_type_at(m.index + 1), rl.spec_data_at(m.index + 1)));
            }
            assert(ae_payload_ok(s, send_label(voters, m)->SendAppendEntries_entry_term, send_label(voters, m)->SendAppendEntries_entry_value, send_label(voters, m)->SendAppendEntries_entry_change, m.index as int, m.log_term as int, m.entries@.len() > 0));
            if m.entries@.len() == 0 && m.index == 0 {
                assert(rl.spec_last_index() == 0);
                assert(m.commit == 0);
            }
        } else {
            // [A8] the probe a heartbeat carries names a pending read (leader_send_ok)
            if m.context@.len() > 0 {
                assert(read_ctxs(s.pending_reads).contains(ctx_view(m.context@)));
            }
            let matched = self.prs.progress@[m.to].matched;
            if m.commit > 0 {
                broadcast use vstd::set::Set::lemma_map_by_contains;
                assert(matched > 0);
                assert(self.match_ids().contains(m.to));
                lemma_rank_key(voters, m.to);
                assert(self.match_view().dom().contains(rank_key(voters)(m.to)));
                assert(self.match_view()[rank_key(voters)(m.to)] == matched);
                assert(s.match_index == self.match_view());
            }
        }
        assert(seq![msg_view(voters, m)] =~= seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: send_label(voters, m)->SendAppendEntries_entry_term,
            value: send_label(voters, m)->SendAppendEntries_entry_value,
            entry_change: send_label(voters, m)->SendAppendEntries_entry_change,
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
            read_ctx: send_label(voters, m)->SendAppendEntries_read_ctx,
        }]);
    }

    /// A fully closed log is at a boundary.
    pub proof fn lemma_closed_at_boundary(&self)
        requires fully_closed(self.log@),
        ensures self.at_boundary(),
    {
        crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
        assert(self.log@.take(self.log@.len() as int) =~= self.log@);
    }

    /// The vote grant, on α: the free vote and the up-to-date log make
    /// LGrantVote hold for the state after the vote is recorded.
    pub proof fn lemma_grant_vote(&self, s_mid: LState, m: Message, pre_vote: u64, sent: Seq<LRaftMessage>)
        requires
            self.r.raft_log.wf(), // [A14 H3] (the view lemmas need it)
            self.r.raft_log.spec_last_index() >= 0,
            self.c@.my_id == rank(self.universe(), self.r.id),
            s_mid.log == self.log_view(),
            s_mid.current_term == m.term as int,
            s_mid.has_voted == (pre_vote != 0),
            s_mid.voted_for == (if pre_vote == 0 { 0int } else { rank(self.universe(), pre_vote) }),
            s_mid.pending_reads == Seq::<LReadReq>::empty(), s_mid.served_ctxs == Set::<int>::empty(), // [A8] a non-leader's
            pre_vote == m.from || pre_vote == 0,
            m.from != 0,
            ({
                let last = self.r.raft_log.spec_last_index();
                let my_last_term: int = if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) };
                m.log_term as int > my_last_term || (m.log_term as int == my_last_term && m.index as int >= last)
            }),
            replay(self.log@) == (LState {
                role: LServerRole::Follower, has_voted: true, voted_for: rank(self.universe(), m.from), ..s_mid
            }),
            sent == seq![LRaftMessage::VoteResponse { term: m.term as int, granted: true, voter: self.c@.my_id }],
        ensures
            action_holds(ActionLabel::GrantVote {
                candidate_term: m.term as int, candidate_last_log_term: m.log_term as int,
                candidate_last_log_index: m.index as int, candidate_id: rank(self.universe(), m.from),
            }, s_mid, replay(self.log@), self.c@, sent),
    {
        let last = self.r.raft_log.spec_last_index();
        assert(s_mid.log.len() == last);
        if last > 0 {
            self.r.raft_log.lemma_match_exact_from_commit(last); // [A14 H3] the last position's term is known
            self.r.raft_log.lemma_view_term(self.base(), last);
            assert(s_mid.log[last - 1].term == self.r.raft_log.spec_term_at(last));
        }
        assert(candidate_log_ok(s_mid, m.log_term as int, m.index as int));
        assert(LGrantVote(s_mid, replay(self.log@), self.c@, m.term as int, m.log_term as int,
            m.index as int, rank(self.universe(), m.from), sent));
    }

    /// The vote refusal, on α: unguarded (the commit position raft-rs attaches
    /// to it is a share of its own, `lemma_share_commit`).
    pub proof fn lemma_reject_vote(&self, s_mid: LState, m: Message, sent: Seq<LRaftMessage>)
        requires
            self.c@.my_id == rank(self.universe(), self.r.id),
            s_mid.current_term == self.r.term as int,
            replay(self.log@) == s_mid,
            sent == seq![LRaftMessage::VoteResponse { term: self.r.term as int, granted: false, voter: self.c@.my_id }],
        ensures
            action_holds(ActionLabel::RejectVote {
                candidate_term: m.term as int, candidate_last_log_term: m.log_term as int,
                candidate_last_log_index: m.index as int, candidate_id: rank(self.universe(), m.from),
            }, s_mid, replay(self.log@), self.c@, sent),
    {
        assert(LRejectVote(s_mid, replay(self.log@), self.c@, m.term as int, m.log_term as int,
            m.index as int, rank(self.universe(), m.from), sent));
    }

    /// A share of this node's commit position (LShareCommit), on α: the full
    /// position (`share_view`, what raft-rs's `commit_info()` yields) or the
    /// empty one (0/0, what a refusal in the term prelude carries).
    pub proof fn lemma_share_commit(&self, s: LState, commit: int, commit_term: int, sent: Seq<LRaftMessage>)
        requires
            self.r.raft_log.wf(), // [A14 H3] (the view lemmas need it)
            s.log == self.log_view(),
            s.commit_index == self.r.raft_log.committed as int,
            s.current_term == self.r.term as int,
            self.r.raft_log.committed <= self.r.raft_log.spec_last_index(),
            replay(self.log@) == s,
            (commit == self.r.raft_log.committed as int
                && commit_term == (if self.r.raft_log.committed == 0 { 0int } else { self.r.raft_log.spec_term_at(self.r.raft_log.committed as int) }))
            || (commit == 0 && commit_term == 0),
            sent == seq![LRaftMessage::CommitInfo { term: self.r.term as int, commit: commit, commit_term: commit_term }],
        ensures
            action_holds(ActionLabel::ShareCommit { commit, commit_term }, s, replay(self.log@), self.c@, sent),
    {
        if commit > 0 {
            self.r.raft_log.lemma_match_exact_from_commit(commit); // [A14 H3]
            self.r.raft_log.lemma_view_term(self.base(), commit);
            assert(s.log[commit - 1].term == self.r.raft_log.spec_term_at(commit));
        }
        assert(commit_info_of(s, commit, commit_term));
        assert(LShareCommit(s, replay(self.log@), self.c@, commit, commit_term, sent));
    }

    // -----------------------------------------------------------
    // Alpha bridges for the election group
    // -----------------------------------------------------------

    /// `is_up_to_date` decides the spec's `candidate_log_ok` on the view.
    pub proof fn lemma_candidate_log_ok(&self, last_index: u64, term: u64)
        requires
            self.r.raft_log.wf(), // [A14 H3] (the view lemmas need it)
            self.r.raft_log.spec_last_index() >= 0,
        ensures
            candidate_log_ok(self.state_view(), term as int, last_index as int) == ({
                let last = self.r.raft_log.spec_last_index();
                let my_last_term: int = if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) };
                term as int > my_last_term || (term as int == my_last_term && last_index as int >= last)
            }),
    {
        let s = self.state_view();
        let last = self.r.raft_log.spec_last_index();
        assert(s.log.len() == last);
        if last > 0 {
            self.r.raft_log.lemma_match_exact_from_commit(last); // [A14 H3]
            self.r.raft_log.lemma_view_term(self.base(), last);
            assert(s.log[last - 1].term == self.r.raft_log.spec_term_at(last));
        }
    }

    /// A recorded grant from a new voter adds it to the vote view; a
    /// recorded refusal, or a repeated vote, leaves the view alone.
    pub proof fn lemma_votes_view_record(pre: &Raft<T>, post: &Raft<T>, id: u64, vote: bool)
        requires
            post.prs.votes@ == (if pre.prs.votes@.contains_key(id) { pre.prs.votes@ } else { pre.prs.votes@.insert(id, vote) }),
            post.prs.conf == pre.prs.conf,
            post.universe == pre.universe,
        ensures
            (!pre.prs.votes@.contains_key(id) && vote) ==> post.votes_view() == pre.votes_view().insert(rank(pre.universe(), id)),
            (pre.prs.votes@.contains_key(id) || !vote) ==> post.votes_view() == pre.votes_view(),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let voters = pre.universe();
        let g0 = pre.prs.votes@.dom().filter(|i: u64| pre.prs.votes@[i]);
        let g1 = post.prs.votes@.dom().filter(|i: u64| post.prs.votes@[i]);
        if !pre.prs.votes@.contains_key(id) && vote {
            assert(g1 =~= g0.insert(id));
            lemma_idx_view_insert(voters, g0, id);
        } else {
            assert(g1 =~= g0);
        }
    }

    /// An empty vote map has an empty vote view.
    pub proof fn lemma_votes_view_empty(&self)
        requires self.prs.votes@ == Map::<u64, bool>::empty(),
        ensures self.votes_view() == Set::<int>::empty(),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(self.prs.votes@.dom().filter(|i: u64| self.prs.votes@[i]) =~= Set::<u64>::empty());
        assert(self.votes_view() =~= Set::<int>::empty());
    }

    /// A won tally means the vote view is a quorum of the applied configuration:
    /// [A9] the votes from members of each half are a majority of it.
    pub proof fn lemma_votes_view_quorum(&self)
        requires
            self.gate_base(),
            self.c_bound(),
            crate::ports::raftrs::ProgressTracker::joint_won_spec(self.prs.conf.voters, self.prs.votes@),
        ensures
            quorum_ok(self.votes_view(), self.config_view(), self.outgoing_view()),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let u = self.universe();
        let votes = self.prs.votes@;
        let granted = votes.dom().filter(|i: u64| votes[i]);
        assert(granted.subset_of(u));
        assert(self.votes_view() == idx_view(u, granted));
        let inc = self.voters();
        let out = self.prs.conf.voters.outgoing_view();
        assert(inc.filter(|id: u64| votes.contains_key(id) && votes[id]) =~= inc.filter(|x: u64| granted.contains(x)));
        assert(out.filter(|id: u64| votes.contains_key(id) && votes[id]) =~= out.filter(|x: u64| granted.contains(x)));
        assert(crate::ports::raftrs::ProgressTracker::quorum_spec(self.prs.conf.voters, granted));
        self.lemma_quorum_spec_view(granted, true);
    }

    /// [A9] This node's index is in its configuration when it is a voter.
    pub proof fn lemma_my_id_in_config(&self)
        requires self.gate_base(), self.c_bound(), self.voters().contains(self.r.id),
        ensures self.config_view().contains(self.c@.my_id),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(idx_view(self.universe(), self.voters()).contains(rank(self.universe(), self.r.id)));
    }

    /// [A9-2] This node's index is among the spec's voters of both halves when it
    /// is a voter of either.
    pub proof fn lemma_my_id_in_voters_of(&self)
        requires self.gate_base(), self.c_bound(), self.all_voters().contains(self.r.id),
        ensures voters_of(self.state_view()).contains(self.c@.my_id),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        self.lemma_voters_of_view();
        assert(idx_view(self.universe(), self.all_voters()).contains(rank(self.universe(), self.r.id)));
    }

    /// [A9] An index interval where no entry is conf-typed is conf-free
    /// (a command reads as NoChange).
    pub proof fn lemma_log_conf_free_of_types(&self, lo: int, hi: int)
        requires
            self.r.raft_log.wf(), // [A14 H3] (the view lemmas need it)
            self.gate_base(),
            lo + 1 >= self.r.raft_log.spec_first_index(), // [A14 H3] the interval is one the node holds (the scan reads it)
            self.r.raft_log.no_conf_typed_in(lo, hi),
        ensures log_conf_free(self.log_view(), lo, hi),
    {
        let rl = self.r.raft_log;
        let log = self.log_view();
        assert forall|i: int| lo < i <= hi && 1 <= i <= log.len() implies (#[trigger] log[i - 1]).change is NoChange by {
            assert(i <= rl.spec_last_index());
            rl.lemma_view_entry(self.base(), i);
            assert(!is_conf_type(rl.spec_type_at(i)));
            lemma_change_view(rl.universe@, rl.spec_type_at(i), rl.spec_data_at(i));
            assert(log[i - 1] == log_entry_of(rl.universe@, rl.spec_term_at(i), rl.spec_type_at(i), rl.spec_data_at(i)));
        }
    }

    /// [A9] The election guards of a spontaneous campaign at this node, for
    /// a segment start state whose configuration and log are this node's:
    /// it is a voter, and no committed configuration entry waits to be
    /// applied (none up to `applied` -- the gate -- and none the scan of
    /// (applied, committed] found).
    pub proof fn lemma_timeout_ok(&self, s: LState)
        requires
            self.gate_base(), self.c_bound(),
            self.all_voters().contains(self.r.id),   // [A9] promotable: a voter of its configuration (either half)
            s.config == self.config_view(),
            s.outgoing == self.outgoing_view(),
            s.log == self.log_view(),
            s.conf_index == self.conf_g(),
            s.commit_index == self.r.raft_log.committed as int,
            log_conf_free(self.log_view(), self.conf_g(), self.r.raft_log.committed as int), // [A10] (was: from `applied`)
        ensures timeout_ok(s, self.c@),
    {
        self.lemma_my_id_in_voters_of();
        assert(voters_of(s) == voters_of(self.state_view()));
        lemma_log_conf_free_iff(s, self.conf_g(), self.r.raft_log.committed as int);
    }

    /// [A9] `LProposeConfChange`'s guard at a leader with no pending change
    /// (raft-rs `pending_conf_index <= applied`): every configuration entry
    /// of its log is applied.
    pub proof fn lemma_confs_applied(&self, s: LState)
        requires
            self.gate_base(), self.gate_role(), self.c_bound(),
            self.r.state == StateRole::Leader,
            self.r.pending_conf_index <= self.r.raft_log.applied,
            s.log == self.log_view(),
            s.conf_index == self.conf_g(),
        ensures confs_applied(s),
    {
        let rl = self.r.raft_log;
        lemma_log_conf_free_sub(s.log, self.r.pending_conf_index as int, rl.spec_last_index(), rl.applied as int, rl.spec_last_index());
        lemma_log_conf_free_join(s.log, self.conf_g(), rl.applied as int, rl.spec_last_index());
        lemma_log_conf_free_iff(s, self.conf_g(), rl.spec_last_index());
    }

    /// [A9] What `apply_conf_change` asks of the host (raft-rs's contract,
    /// "the app must call this when it applies a configuration change", made
    /// explicit): the change is the next committed configuration entry's and
    /// gated (a voter change, a joint entry or a leave, naming nodes of the
    /// universe). [A9 B35] A leader does not apply a change that leaves it without
    /// a vote: its own removal, or a leave of a joint configuration it is only in
    /// the outgoing half of (it steps down or transfers leadership first; raft-rs
    /// keeps such a leader in office without a progress of its own and aborts on
    /// the next commit or persist, findings.md 5 and 6). A follower applying
    /// either is inside the gate. Whether the changer accepts the entry is not
    /// the host's to promise: a refused entry (a simple change in a joint
    /// configuration, a leave in a stable one, a change down to no voters) is
    /// returned as raft-rs's error and read as the spec's no-op apply.
    pub open spec fn apply_pre(&self, cc: ConfChangeV2) -> bool {
        let u = self.universe();
        let v = cc_v2_view(cc);
        let s = self.state_view();
        &&& gated_cc(u, v)
        &&& exists|i: int| #[trigger] conf_entry_at(s, i) && self.conf_g() < i <= self.r.raft_log.committed
                && no_conf_entry_in(s, self.conf_g(), i - 1) && s.log[i - 1].change == gated_cc_view(u, v)
        &&& (simple_shape(v) && v.changes[0].change_type != ConfChangeType::AddNode && v.changes[0].node_id == self.r.id ==>
                self.r.state != StateRole::Leader)   // its own removal or demotion
        &&& (leave_shape(v) && self.r.state == StateRole::Leader ==> self.voters().contains(self.r.id))
    }

    /// [A9] What advancing the applied cursor asks of the host: every
    /// configuration entry up to `applied` has been applied (in order, through
    /// `apply_conf_change`).
    pub open spec fn apply_ok(&self, applied: int) -> bool {
        log_conf_free(self.log_view(), self.conf_g(), applied)
    }

    /// [A9] A configuration proposal names a node of the universe (the
    /// universe is ghost, so this is the caller's contract, not the
    /// boundary validator's: gate row B34).
    pub open spec fn propose_in_universe(&self, m: Message) -> bool {
        propose_in_universe_of(self.universe(), m)
    }

    /// [A9] A key of the match view is the rank of a node the view records.
    pub proof fn lemma_match_view_dom_key(&self, id: u64)
        requires self.universe().contains(id), self.match_view().dom().contains(rank(self.universe(), id) as u64),
        ensures self.match_ids().contains(id),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let u = self.universe();
        let k = rank(u, id) as u64;
        let x = unrank_key(u)(k);
        assert(self.match_ids().contains(x));
        lemma_rank_key(u, id);
        assert(unrank_key(u)(rank_key(u)(id)) == id);
        assert(rank_key(u)(id) == k);
    }

    // -----------------------------------------------------------
    // Base case: LInit, then LLoadConfig
    // -----------------------------------------------------------

    /// [A9] The applied configuration is loaded at construction: one
    /// spontaneous, closed segment `Tick, Set(Config), Close(LoadConfig)`
    /// on the empty log, after which the node is coupled.
    pub fn load_config(&mut self)
        requires
            old(self).log@ == Seq::<GEntry>::empty(),
            old(self).r.term == 0,
            old(self).r.vote == 0,
            old(self).r.state == StateRole::Follower,
            old(self).r.raft_log.spec_last_index() == 0,
            old(self).r.raft_log.committed == 0,
            old(self).votes_g() == Set::<int>::empty(),
            old(self).match_g() == Map::<u64, u64>::empty(),
            old(self).next_g() == Map::<u64, u64>::empty(),
            old(self).r.read_only.len() == 0,
            old(self).r.read_states@.len() == 0, // [A13 F2]
            old(self).served_g() == Set::<int>::empty(),
            old(self).conf_g() == 0, // [A9]
            old(self).voters() == old(self).universe(), // the initial configuration is the universe
            old(self).prs.conf.voters.outgoing_view() == Set::<u64>::empty(), // [A9-2] and stable
            old(self).wf(), old(self).gate(), old(self).c_bound(), old(self).role_inv(), old(self).wire_ok(),
        ensures
            self.inv(),
            ghost_frame(old(self), self),
    {
        let ghost c = self.c@;
        proof {
            self.lemma_init_replay(); crate::ports::raftrs::certs::lemma_certs_empty(self.c@, self.universe());
            assert(self.r.read_states@ =~= Seq::<crate::ports::raftrs::read_only::ReadState>::empty()); // [A13 F2]
            crate::ports::raftrs::outputs::lemma_read_outs_empty(self.log@);
        }
        let ghost l0 = self.log@;
        self.log = Ghost(l0.push(GEntry::Tick));
        proof {
            lemma_seg_open(l0, GEntry::Tick, c);
            lemma_routed_push_non_close(l0, GEntry::Tick);
            self.lemma_wire_ok_push(l0, GEntry::Tick);
            crate::ports::raftrs::certs::lemma_marks_kept_push_auto(l0, GEntry::Tick); // [A14 H2]
        }
        self.ghost_set(Ghost(LogField::Config), Ghost(LogValue::VIntSet(c.init_config)));
        proof {
            assert(replay(self.log@) == (LState { config: c.init_config, ..init_state() }));
            assert(c.init_config == self.config_view());
            assert(self.coupled());
            assert(seg_state(self.log@) == init_state());
            assert(seg_sends(self.log@) == Seq::<LRaftMessage>::empty());
            assert(LLoadConfig(init_state(), replay(self.log@), c, seg_sends(self.log@)));
            assert(seg_dsts_ok(self.log@, ActionLabel::LoadConfig)) by {
                lemma_no_send_entries(self.log@, last_boundary(self.log@), self.log@.len() as int);
            }
        }
        self.close_seg(Ghost(ActionLabel::LoadConfig));
    }

    /// The empty ghost log replays to `init_state`, and the fresh node's view
    /// is `init_state` with its configuration.
    pub proof fn lemma_init_replay(&self)
        requires
            self.log@ == Seq::<GEntry>::empty(),
            self.r.term == 0,
            self.r.vote == 0,
            self.r.state == StateRole::Follower,
            self.r.raft_log.spec_last_index() == 0,
            self.r.raft_log.committed == 0,
            self.votes_g() == Set::<int>::empty(),
            self.match_g() == Map::<u64, u64>::empty(),
            self.next_g() == Map::<u64, u64>::empty(),
            self.r.read_only.len() == 0,
            self.served_g() == Set::<int>::empty(),
            self.conf_g() == 0, // [A9]
            self.prs.conf.voters.outgoing_view() == Set::<u64>::empty(), // [A9-2]
        ensures
            replay(self.log@) == init_state(),
            self.state_view() == (LState { config: self.config_view(), ..init_state() }),
            log_inv(self.log@, self.c@),
            fully_closed(self.log@),
            log_wf(self.log@),
            routed(self.log@),
    {
        assert(self.log_view() =~= Seq::<LLogEntry>::empty());
        assert(self.reads_view() =~= Seq::<LReadReq>::empty());
        self.lemma_outgoing_view_empty();
        assert(replay(self.log@) == init_state());
        lemma_empty_log_refines(self.c@);
        lemma_routed_empty();
    }


}

} // verus!
