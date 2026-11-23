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
    &&& hb_probes_sent(e, target)   // [A24, phase 2] the read probes
}

/// [A24, phase 2] The read probes an event's request carries are sends the leader recorded.
pub(crate) open spec fn hb_probes_sent(e: Engine, target: u64) -> bool {
    wires_sent(e.state.glog(), crate::ports::openraft::coupling::stream::probe_wires(e, target))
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
    crate::ports::openraft::coupling::stream::lemma_probe_wires_sent(e, target);   // [A24, phase 2]
}

// ---------------------------------------------------------------
// [A24] The heartbeats as hand-overs: what the events the carrier passes to the workers are, as the components the
// run model reads (docs/ghost-log/openraft/roadmap.md 0.10)
// ---------------------------------------------------------------

/// The components one event stands for: the entry-less append at the target's matching, the share of every
/// position up to the commit, and the read probes (phase 2), each to the target. An event for a node outside the universe is outside the model.
pub(crate) open spec fn hb_wires_one(e: Engine, target: u64, ev: HeartbeatEvent) -> Seq<(int, LRaftMessage)> {
    let st = e.state;
    let u = st.universe();
    let s = replay(st.glog());
    let top: int = match ev.cluster_committed { None => 0, Some(c) => c.index as int };
    if u.contains(target) {
        seq![(rank(u, target), comp_msg(u, st.vote.data, ev.matching, None))] + Seq::new((top + 1) as nat, |k: int| (rank(u, target), ci_msg(s, k)))
            + crate::ports::openraft::coupling::stream::probe_wires(e, target)   // [A24, phase 2] the read probes
    } else {
        Seq::empty()
    }
}

/// [A24, phase 2, step 3] The physical message an event stands for: the entry-less AppendEntries request at the
/// target's matching, at the leader's vote (the worker builds it from the event: K row 58).
pub(crate) open spec fn hb_pmsg(e: Engine, ev: HeartbeatEvent) -> crate::ports::openraft::coupling::wire::PMsg {
    crate::ports::openraft::coupling::wire::PMsg::AppendReq(e.state.vote.data, ev.matching, Seq::empty())
}

/// The components of a batch of events, each tagged with its event's request.
pub(crate) open spec fn hb_twires(e: Engine, evs: Seq<(u64, HeartbeatEvent)>) -> Seq<crate::ports::openraft::coupling::wire::TIo>
    decreases evs.len(),
{
    if evs.len() == 0 { Seq::empty() } else {
        hb_twires(e, evs.drop_last()) + crate::ports::openraft::coupling::wire::tg(hb_wires_one(e, evs.last().0, evs.last().1), hb_pmsg(e, evs.last().1))
    }
}

/// The tagged batch is the batch's components, and it holds every payload reading of each event's request: the
/// entry-less component, to the event's target.
pub(crate) proof fn lemma_hb_twires(e: Engine, evs: Seq<(u64, HeartbeatEvent)>)
    ensures
        crate::ports::openraft::coupling::wire::proj(hb_twires(e, evs)) == hb_wires(e, evs),
        crate::ports::openraft::coupling::wire::closed(e.state.universe(), e.state.gc().my_id, hb_twires(e, evs)),
    decreases evs.len(),
{
    let u = e.state.universe();
    let me = e.state.gc().my_id;
    if evs.len() == 0 {
        assert(crate::ports::openraft::coupling::wire::proj(hb_twires(e, evs)) =~= hb_wires(e, evs));
        crate::ports::openraft::coupling::wire::lemma_closed_empty(u, me);
    } else {
        let (t, ev) = evs.last();
        lemma_hb_twires(e, evs.drop_last());
        let ws = hb_wires_one(e, t, ev);
        let pm = hb_pmsg(e, ev);
        crate::ports::openraft::coupling::wire::lemma_proj_add(hb_twires(e, evs.drop_last()), crate::ports::openraft::coupling::wire::tg(ws, pm));
        crate::ports::openraft::coupling::wire::lemma_proj_tg(ws, pm);
        let c0 = comp_msg(u, e.state.vote.data, ev.matching, None);
        assert(crate::ports::openraft::coupling::wire::seg_comps(u, e.state.vote.data, ev.matching, Seq::empty()) =~= seq![c0, c0]);
        assert forall|k: int, r: LRaftMessage| #![trigger ws[k], crate::ports::openraft::coupling::wire::pread(u, me, pm, r)] 0 <= k < ws.len() && crate::ports::openraft::coupling::wire::pread(u, me, pm, r) implies ws.contains((ws[k].0, r)) by {
            assert(seq![c0, c0].contains(r));
            assert(r == c0);
            assert(u.contains(t));
            assert(ws[0] == (rank(u, t), c0));
            assert(ws[k].0 == rank(u, t));
        }
        crate::ports::openraft::coupling::wire::lemma_closed_tg(u, me, ws, pm);
        crate::ports::openraft::coupling::wire::lemma_closed_add(u, me, hb_twires(e, evs.drop_last()), crate::ports::openraft::coupling::wire::tg(ws, pm));
    }
}

/// The components of a batch of events, in order.
pub(crate) open spec fn hb_wires(e: Engine, evs: Seq<(u64, HeartbeatEvent)>) -> Seq<(int, LRaftMessage)>
    decreases evs.len(),
{
    if evs.len() == 0 { Seq::empty() } else { hb_wires(e, evs.drop_last()) + hb_wires_one(e, evs.last().0, evs.last().1) }
}

/// A component handed out is a send the log holds: to its destination, or (a share of the commit, which the log
/// records as a broadcast) to destination 0.
pub(crate) open spec fn wire_sent(l: Seq<crate::protocol::RaftOR::ghost_log::Entry>, w: (int, LRaftMessage)) -> bool {
    sent_to(l, w.0, w.1) || (w.1 is CommitInfo && sent_to(l, 0, w.1))
}

pub(crate) open spec fn wires_sent(l: Seq<crate::protocol::RaftOR::ghost_log::Entry>, ws: Seq<(int, LRaftMessage)>) -> bool {
    forall|i: int| 0 <= i < ws.len() ==> wire_sent(l, #[trigger] ws[i])
}

/// IOMatch for the events handed out: every component they stand for is a send the leader recorded.
pub(crate) proof fn lemma_hb_wires_sent(e: Engine, evs: Seq<(u64, HeartbeatEvent)>)
    requires hb_events_sent(e, evs),
    ensures wires_sent(e.state.glog(), hb_wires(e, evs)),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let d = evs.drop_last();
        assert forall|i: int| #![trigger d[i]] 0 <= i < d.len() && e.state.universe().contains(d[i].0) implies hb_sent(e, d[i].0, d[i].1) by {
            assert(d[i] == evs[i]);
        }
        lemma_hb_wires_sent(e, d);
        let a = hb_wires(e, d);
        let b = hb_wires_one(e, evs.last().0, evs.last().1);
        let l = e.state.glog();
        assert forall|i: int| 0 <= i < (a + b).len() implies wire_sent(l, #[trigger] (a + b)[i]) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                let j = i - a.len();
                assert((a + b)[i] == b[j]);
                assert(e.state.universe().contains(evs.last().0));
                assert(evs[evs.len() - 1] == evs.last());
                assert(hb_sent(e, evs.last().0, evs.last().1));
                let s = replay(l);
                let top: int = match evs.last().1.cluster_committed { None => 0, Some(c) => c.index as int };
                if 0 < j <= top + 1 {
                    assert(b[j].1 == ci_msg(s, j - 1));
                    assert(sent_to(l, 0, ci_msg(s, j - 1)));
                    assert(ci_msg(s, j - 1) is CommitInfo);
                } else if j > top + 1 {
                    let pw = crate::ports::openraft::coupling::stream::probe_wires(e, evs.last().0);
                    assert(b[j] == pw[j - top - 2]);
                    assert(hb_probes_sent(e, evs.last().0));
                    assert(wire_sent(l, pw[j - top - 2]));
                }
            }
        }
    }
}

/// [contract-framework §8.6] The heartbeat step in the library's form: what the send record gained (the batch's
/// components) is recorded in the log, each to its destination or as a broadcast.
pub(crate) proof fn lemma_hb_sent_step(pre: Engine, post: Engine, evs: Seq<(u64, HeartbeatEvent)>)
    requires
        crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, hb_twires(pre, evs)),
        wires_sent(post.state.glog(), hb_wires(pre, evs)),
        crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, hb_twires(pre, evs)),
    ensures Engine::sent_step(pre, post),
{
    lemma_hb_twires(pre, evs);
    let ws = hb_twires(pre, evs);
    let ps = crate::ports::openraft::coupling::wire::proj(ws);
    let l = post.state.glog();
    assert forall|x: int| 0 <= x < ps.len() implies crate::ports::openraft_exec_bridge::recorded_to(l, (#[trigger] ps[x]).0, ps[x].1) by {
        let w = ps[x];
        lemma_hb_wires_kind(pre, evs, x);
        assert(wire_sent(l, hb_wires(pre, evs)[x]));
        if sent_to(l, w.0, w.1) { crate::ports::openraft_exec_bridge::lemma_sent_to_recorded(l, w.0, w.1); } else { crate::ports::openraft_exec_bridge::lemma_sent_to_recorded(l, 0, w.1); }
    }
    Engine::lemma_sent_step_of(pre, post, ws);
}

/// No component of a heartbeat batch is a read reply (the one kind whose destination is not its send's).
pub(crate) proof fn lemma_hb_wires_kind(e: Engine, evs: Seq<(u64, HeartbeatEvent)>, x: int)
    requires 0 <= x < hb_wires(e, evs).len(),
    ensures !(hb_wires(e, evs)[x].1 is ReadIndexResp),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let a = hb_wires(e, evs.drop_last());
        if x < a.len() {
            lemma_hb_wires_kind(e, evs.drop_last(), x);
            assert(hb_wires(e, evs)[x] == a[x]);
        } else {
            assert(hb_wires(e, evs)[x] == hb_wires_one(e, evs.last().0, evs.last().1)[x - a.len()]);
        }
    }
}

} // verus!
