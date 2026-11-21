//! [O10-15] IOMatch for the heartbeat workers' requests (coupling.md §2.14). The leader broadcasts, per follower, an
//! event carrying the follower's matching and the cluster commit (the lifted `broadcast_heartbeat`); the worker sends
//! `AppendEntries { vote, prev_log_id: matching, entries: [], leader_commit }` (K row 58). The follower reads it as the
//! entry-less component at `matching` and, through its commit step, a share of a position at most the commit. Both
//! are sends the leader recorded (`sends_ok`, the eager record): the queue the host is handed is IOMatch's.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::replay;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::core::heartbeat::HeartbeatEvent;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::follow::comp_msg;
use crate::ports::openraft::coupling::view::log_id_index;
use crate::ports::openraft::coupling::sends::{sent_to, ci_msg};
use crate::ports::openraft::coupling::stream::{held_prev, snap_base, lemma_comp_sent, lemma_menu};

verus! {

/// [O10-15] The cluster commit's log id lies within the local commit: the shares of every position up to it are on
/// the leader's menu.
pub(crate) open spec fn hb_commit_le(e: Engine) -> bool {
    match e.state.cc_lid() { None => true, Some(c) => (c.index as int) <= e.state.commit_view() }
}

/// [O10-15] The leader's own-vote case of `hb_commit_le`: a cluster commit at its vote, of its own term.
pub(crate) open spec fn hb_commit_own(e: Engine) -> bool {
    match e.state.io_state.cluster_committed.value {
        Some(cc) => cc.committed_vote.leader_id == e.state.vote.data.leader_id
            && (cc.log_id matches Some(c) ==> c.leader_id == e.state.vote.data.leader_id),
        None => true,
    }
}

/// [O10-15] An event for `target` built from the Engine `e`: the target's matching in the leader's progress, and the
/// cluster commit's log id.
pub(crate) open spec fn hb_event_ok(e: Engine, target: u64, ev: HeartbeatEvent) -> bool {
    let vp = e.leader.unwrap().progress;
    &&& target != e.config.id
    &&& exists|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].id == target && vp.entries@[j].matching == ev.matching
    &&& ev.cluster_committed == e.state.cc_lid()
}

/// [O10-15] IOMatch for the request a worker builds from the event (K row 58): the entry-less component at the
/// matching is a send to the target, and the share of every position up to the commit is a send (the broadcast's
/// destination 0, as `LShareCommit` records it).
pub(crate) open spec fn hb_sent(e: Engine, target: u64, ev: HeartbeatEvent) -> bool {
    let st = e.state;
    let u = st.universe();
    let l = st.glog();
    let s = replay(l);
    let top: int = match ev.cluster_committed { None => 0, Some(c) => c.index as int };
    &&& sent_to(l, rank(u, target), comp_msg(u, st.vote.data, ev.matching, None))
    &&& forall|k: int| #![trigger ci_msg(s, k)] 0 <= k <= top ==> sent_to(l, 0, ci_msg(s, k))
}

/// [O10-15] Every event handed to the host, to a node of the universe (a node outside it is outside the model, K1).
pub(crate) open spec fn hb_events_sent(e: Engine, evs: Seq<(u64, HeartbeatEvent)>) -> bool {
    forall|i: int| #![trigger evs[i]] 0 <= i < evs.len() && e.state.universe().contains(evs[i].0) ==> hb_sent(e, evs[i].0, evs[i].1)
}

/// [O10-15] At its own vote, a leader's cluster commit is within its local commit (`lead_cc_e`, one log's ids).
pub(crate) proof fn lemma_hb_commit_own(e: Engine)
    requires e.inv(), e.leader is Some, hb_commit_own(e),
    ensures hb_commit_le(e),
{
    let st = e.state;
    assert(e.roles_ok());
    assert(e.universe_ok());
    assert(e.lead_cc_e());
    reveal(crate::ports::openraft::raft_state::RaftState::wf);
    if let Some(cc) = st.io_state.cluster_committed.value {
        if let Some(c) = cc.log_id {
            crate::ports::openraft::coupling::stream::lemma_own_commit_index(st, c);
        }
    }
}

/// [O10-15] The heartbeat's IOMatch, one event.
pub(crate) proof fn lemma_hb_sent(e: Engine, target: u64, ev: HeartbeatEvent)
    requires e.inv(), e.leader is Some, hb_event_ok(e, target, ev), hb_commit_le(e), e.state.universe().contains(target),
    ensures hb_sent(e, target, ev),
{
    let st = e.state;
    let u = st.universe();
    let l = st.glog();
    let s = replay(l);
    let vp = e.leader.unwrap().progress;
    let j = choose|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].id == target && vp.entries@[j].matching == ev.matching;
    assert(e.leader_ok(e.state.gview()));
    assert(held_prev(st, ev.matching, st.gview()));
    assert(log_id_index(ev.matching) <= replay(st.glog()).log.len());
    assert(snap_base(e, st.vote.data.leader_id, target)) by { reveal(snap_base); }
    lemma_comp_sent(e, st.vote.data, target, ev.matching, None);
    lemma_menu(e, target);
    assert(e.coupled());
    assert(s.commit_index == st.commit_view());
    let top: int = match ev.cluster_committed { None => 0, Some(c) => c.index as int };
    assert forall|k: int| #![trigger ci_msg(s, k)] 0 <= k <= top implies sent_to(l, 0, ci_msg(s, k)) by {
        assert(k <= s.commit_index);
        assert(sent_to(l, 0, ci_msg(s, k)));
    }
}

} // verus!
