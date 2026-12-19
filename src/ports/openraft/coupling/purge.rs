//! [O4-5] The purge (coupling.md §2.1): the log ids drop the prefix up to the purge target, the shadow log keeps it
//! (raft-rs A10's device), so the spec sees no step. The target is a committed id this log holds (`snap_in`).

use vstd::prelude::*;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::engine::{Engine, LogIdList};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::{LogIdOf, CommittedLeaderIdOf};

verus! {

broadcast use crate::protocol::ghost_log_exec::group_grows; // [OCH-5] the storage record's growth through the output frame

/// [O4-5, K row 46] A built snapshot's metadata: its last log id is a committed id of this log.
pub open spec fn built_snap_ok(st: RaftState, meta: Option<crate::ports::openraft::type_config::alias::SnapshotMetaOf>) -> bool {
    match meta {
        Some(m) => match m.last_log_id {
            // [contract audit] and it is not behind the scheduled purge target: the state machine's applied state is
            // never behind it (upstream #2222, fixed on main: a restart accepted a state machine behind the purged logs)
            Some(x) => st.low_in(x) && match st.purge_upto { Some(u) => u.index <= x.index, None => true },
            None => true,
        },
        None => true,
    }
}

/// [O4-5] What the install's log-id reasoning starts from (the state's invariant parts, a well-formed snapshot id).
pub open spec fn install_pre(st: RaftState, x: LogIdOf) -> bool {
    &&& st.wf() && st.has_room()
    &&& st.log_ids_agree(st.gview()) && st.log_mono(st.gview()) && st.gate_log(st.gview()) && st.commit_in()
    &&& st.universe().finite()
    &&& log_id_wf(st.universe(), Some(x)) && x.index >= 1
}

/// [O4-5] The install's log ids: purged up to the snapshot's id where the log holds it, else only that id remains.
pub open spec fn install_ids(l0: LogIdList<CommittedLeaderIdOf>, l1: LogIdList<CommittedLeaderIdOf>, x: LogIdOf) -> bool {
    ||| (l0.at_view(x.index as int) == Some(x) && purged_by(l0, l1, x))
    ||| (l0.at_view(x.index as int) != Some(x) && l1.purged == Some(x) && l1.key_log_ids@.len() == 0)
}

/// The state with the purged log ids.
pub open spec fn with_ids(st: RaftState, l1: LogIdList<CommittedLeaderIdOf>) -> RaftState {
    RaftState { log_ids: l1, ..st }
}

/// [contract audit, B rows 19 and 20] A purge index at or above the scheduled target and at most the snapshot's is
/// held, and its log id is at or above the target: the target is held, and at most the snapshot; the snapshot is held
/// or purged (`snap_in`).
pub proof fn lemma_purge_index(st: RaftState, i: int)
    requires
        st.log_ids.wf(),
        st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()), st.snap_in(),
        st.snapshot_meta.last_log_id matches Some(x) && i <= x.index,
        0 <= i,
        match st.purge_upto { Some(u) => u.index <= i, None => true },
    ensures
        st.log_ids.at_view(i) is Some,
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&st.purge_upto, &st.log_ids.at_view(i)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st.log_ids;
    let x = st.snapshot_meta.last_log_id.unwrap();
    lemma_at_view_beyond(l);
    match st.purge_upto {
        Some(u) => {
            assert(l.at_view(u.index as int) == Some(u));
            if i == u.index {
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(u, u);
            } else {
                // the snapshot is held: purged at or below the target would put it below `i`
                assert(l.at_view(x.index as int) == Some(x));
                let li = l.at_view(i).unwrap();
                let us = st.universe();
                let g = crate::protocol::RaftOR::ghost_log::replay(st.glog()).log;
                assert(li.index == i);
                lemma_at_view_holds(l, i);
                assert(g[i - 1].term == enc(us, li.leader_id.term, li.leader_id.node_id));   // well formed: held at a leader above term 0
                if u.index == 0 {
                    assert(log_id_wf(us, l.at_view(0)));
                } else {
                    lemma_at_view_holds(l, u.index as int);
                    assert(g[u.index - 1].term == enc(us, u.leader_id.term, u.leader_id.node_id));
                }
                lemma_leader_below(st, li, u);
                crate::ports::openraft::coupling::follow::lemma_lid_gt(us, li, u);
            }
        }
        None => {
            assert(l.purged is None);
            assert(l.at_view(x.index as int) == Some(x));
        }
    }
}

/// [contract audit, B row 10] A purge (or an install that keeps the log above the snapshot) keeps `id_in`: an id at
/// or above the new purged id stays held; one below it is at most it in the log-id order (one log: the leaders do not
/// decrease), directly or through the old purged id.
pub proof fn lemma_id_in_purge(st: RaftState, l1: LogIdList<CommittedLeaderIdOf>, u: LogIdOf, x: LogIdOf)
    requires
        st.log_ids.wf(),
        st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()),
        crate::ports::openraft::coupling::member::id_in(st.log_ids, x),
        purged_by(st.log_ids, l1, u),
    ensures crate::ports::openraft::coupling::member::id_in(l1, x),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
    crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
    let l0 = st.log_ids;
    let us = st.universe();
    let g = crate::protocol::RaftOR::ghost_log::replay(st.glog()).log;
    lemma_at_view_beyond(l0);
    // the held id at the new purged index, well formed
    if u.index >= 1 {
        lemma_at_view_holds(l0, u.index as int);
        assert(g[u.index - 1].term == enc(us, u.leader_id.term, u.leader_id.node_id));
    } else {
        assert(log_id_wf(us, l0.at_view(0)));
    }
    crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, u);
    if x.index == 0 && x.leader_id.term == 0 {
    } else if l0.at_view(x.index as int) == Some(x) {
        if (x.index as int) < (u.index as int) {
            if x.index >= 1 {
                lemma_at_view_holds(l0, x.index as int);
                assert(g[x.index - 1].term == enc(us, x.leader_id.term, x.leader_id.node_id));
            } else {
                assert(log_id_wf(us, l0.at_view(0)));
            }
            lemma_leader_below(st, u, x);
            crate::ports::openraft::coupling::follow::lemma_lid_gt(us, u, x);
        }
    } else {
        // at most the old purged id, which is held and below the new one
        let p0 = l0.purged.unwrap();
        assert(l0.at_view(p0.index as int) == Some(p0));
        if p0.index >= 1 {
            lemma_at_view_holds(l0, p0.index as int);
            assert(g[p0.index - 1].term == enc(us, p0.leader_id.term, p0.leader_id.node_id));
        } else {
            assert(log_id_wf(us, l0.at_view(0)));
        }
        lemma_leader_below(st, u, p0);
        crate::ports::openraft::coupling::follow::lemma_lid_gt(us, u, p0);
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, p0);
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p0, u);
    }
}

/// A held id's leader is at most the target's when it lies below the target: the shadow log's terms do not decrease,
/// and they are the held ids' leaders.
pub proof fn lemma_leader_below(st: RaftState, u: LogIdOf, x: LogIdOf)
    requires
        st.log_ids.wf(),
        st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()),
        st.log_ids.at_view(u.index as int) == Some(u),
        st.log_ids.at_view(x.index as int) == Some(x),
        x.index <= u.index,
    ensures
        enc(st.universe(), x.leader_id.term, x.leader_id.node_id) <= enc(st.universe(), u.leader_id.term, u.leader_id.node_id),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st.log_ids;
    let u_set = st.universe();
    let g = crate::protocol::RaftOR::ghost_log::replay(st.glog()).log;
    lemma_at_view_beyond(l);
    if x.index == 0 {
        assert(log_id_wf(u_set, l.at_view(0)));
        assert(x.leader_id.term == 0);
    } else {
        lemma_at_view_holds(l, x.index as int);
        lemma_at_view_holds(l, u.index as int);
        assert(g[x.index - 1].term == enc(u_set, x.leader_id.term, x.leader_id.node_id));
        assert(g[u.index - 1].term == enc(u_set, u.leader_id.term, u.leader_id.node_id));
        if x.index < u.index { assert(g[x.index - 1].term <= g[u.index - 1].term); }
    }
}

/// [O4-5] The purged id lies below a snapshot above the commit: it is at most the commit (the log's leaders do not
/// decrease), and the snapshot's last id is above the commit at a greater index.
pub proof fn lemma_purged_below_snap(st: RaftState, x: LogIdOf)
    requires
        st.log_ids.wf(),
        st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()), st.commit_in(),
        st.universe().finite(),
        log_id_wf(st.universe(), Some(x)), x.index >= 1,
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(x), &st.io_state.apply_progress.accepted) == Some(core::cmp::Ordering::Greater),
        st.io_state.apply_progress.accepted matches Some(c) ==> x.index > c.index,
    ensures
        st.log_ids.purged matches Some(p) ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&p, &x) == Some(core::cmp::Ordering::Less),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    let us = st.universe();
    let l = st.log_ids;
    if let Some(p) = l.purged {
        lemma_at_view_beyond(l);
        assert(l.at_view(p.index as int) == Some(p));
        assert(log_id_wf(us, Some(p))) by {
            if p.index == 0 { assert(l.at_view(0) == Some(p)); }
            else {
                lemma_at_view_holds(l, p.index as int);
                assert(l.holds_index(p.index as int) && l.leader_at(p.index as int) == p.leader_id);
                assert(crate::protocol::RaftOR::ghost_log::replay(st.glog()).log[p.index - 1].term == enc(us, p.leader_id.term, p.leader_id.node_id));
            }
        }
        // the snapshot's leader is at least the commit's, which is at least the purged id's
        assert(enc(us, p.leader_id.term, p.leader_id.node_id) <= enc(us, x.leader_id.term, x.leader_id.node_id)) by {
            crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, p);
            if let Some(c) = st.io_state.apply_progress.accepted {
                assert(st.lid_in(c));
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, c);
                lemma_enc_order(us, x.leader_id.term, x.leader_id.node_id, c.leader_id.term, c.leader_id.node_id);
                lemma_enc_order(us, c.leader_id.term, c.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
                if p.index == 0 {
                    assert(p.leader_id.term == 0);
                } else {
                    if c.index >= 1 { lemma_at_view_holds(l, c.index as int); }
                    lemma_leader_below(st, c, p);
                }
            } else {
                assert(p.index == 0);
                assert(p.leader_id.term == 0);
            }
        }
        assert(x.index > p.index);
        crate::ports::openraft::coupling::follow::lemma_lid_gt(us, x, p);
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, x);
    }
}

/// A log id of the log stays one after the purge.
pub proof fn lemma_lid_in_purge(st: RaftState, l1: LogIdList<CommittedLeaderIdOf>, u: LogIdOf, m: LogIdOf)
    requires
        st.log_ids.wf(),
        st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()),
        purged_by(st.log_ids, l1, u),
        st.lid_in(m),
    ensures
        with_ids(st, l1).lid_in(m),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l0 = st.log_ids;
    let us = st.universe();
    let st1 = with_ids(st, l1);
    lemma_at_view_beyond(l0);
    lemma_at_view_beyond(l1);
    // the held indices of the purged list are held before, at the same ids
    if l1.holds_index(m.index as int) {
        lemma_at_view_holds(l1, m.index as int);
        lemma_at_view_holds(l0, m.index as int);
    }
    // below the target: a leader at most the target's
    if (m.index as int) < (u.index as int) {
        if m.index == 0 {
            assert(m.leader_id.term == 0);
        } else if l0.holds_index(m.index as int) {
            lemma_at_view_holds(l0, m.index as int);
            lemma_leader_below(st, u, m);
        } else {
            // below the old purged id: at most its leader, and it at most the target's
            let p0 = l0.purged.unwrap();
            assert((m.index as int) < (p0.index as int));
            assert(l0.at_view(p0.index as int) == Some(p0));
            lemma_leader_below(st, u, p0);
        }
    }
}

impl Engine {
    /// [O4-5] A purge to the purge target keeps the invariant (the spec sees no step).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_inv_purge(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { log_ids: post.state.log_ids, ..pre.state }, output: post.output, ..pre }),
            out_frame(pre.output, post.output),
            post.state.log_ids == pre.state.log_ids
                || (pre.state.purge_upto matches Some(u) && purged_by(pre.state.log_ids, post.state.log_ids, u)),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        if post.state.log_ids == pre.state.log_ids {
            Engine::lemma_inv_out(pre, post);
            return;
        }
        reveal(crate::ports::openraft::engine::LogIdList::wf);
        let st = pre.state;
        let st1 = post.state;
        let u = st.purge_upto.unwrap();
        let l0 = st.log_ids;
        let l1 = st1.log_ids;
        assert(st1 == with_ids(st, l1));
        // [contract audit] the memberships' log ids: kept, or below the new purged id and at most it
        if let Some(x) = (*st.membership_state.effective).log_id { lemma_id_in_purge(st, l1, u, x); }
        if let Some(x) = (*st.membership_state.committed).log_id { lemma_id_in_purge(st, l1, u, x); }
        assert(st1.mem_ids_in());
        lemma_at_view_beyond(l0);
        lemma_at_view_beyond(l1);
        lemma_at_view_last(l0);
        lemma_at_view_last(l1);
        // the last id stays
        assert(l0.last_spec() is Some);
        assert(l1.last_spec() == l0.last_spec()) by {
            let x0 = l0.last_spec().unwrap();
            let x1 = l1.last_spec().unwrap();
            assert(l1.at_view(x0.index as int) == Some(x0));
        }
        // every log id of the log stays one
        assert forall|m: LogIdOf| #[trigger] st.lid_in(m) implies st1.lid_in(m) by {
            lemma_lid_in_purge(st, l1, u, m);
        }
        // the log ids agree with the shadow log where they still hold
        assert forall|p: int| #![trigger crate::protocol::RaftOR::ghost_log::replay(st1.glog()).log[p]] 0 <= p < crate::protocol::RaftOR::ghost_log::replay(st1.glog()).log.len() && l1.holds_index(p + 1) implies
            crate::protocol::RaftOR::ghost_log::replay(st1.glog()).log[p].term == enc(st1.universe(), l1.leader_at(p + 1).term, l1.leader_at(p + 1).node_id)
            && st1.universe().contains(l1.leader_at(p + 1).node_id) && l1.leader_at(p + 1).term > 0 by {
            lemma_at_view_holds(l1, p + 1);
            lemma_at_view_holds(l0, p + 1);
        }
        assert(st1.log_ids_agree(st1.gview()));
        assert(st1.gate_log(st1.gview()));
        assert(st1.commit_in());
        // the snapshot and the purge target: held at or above the target, else below the new purged id
        assert(st1.snap_in()) by {
            if let Some(x) = st.snapshot_meta.last_log_id { if l0.at_view(x.index as int) == Some(x) && x.index >= u.index { assert(l1.at_view(x.index as int) == Some(x)); } }
            if let Some(x) = st.purge_upto { if l0.at_view(x.index as int) == Some(x) && x.index >= u.index { assert(l1.at_view(x.index as int) == Some(x)); } }
        }
        // the accepted id and the cluster commit: where the log ids still hold, as before
        assert forall|x: LogIdOf| #[trigger] st.id_here(x) implies st1.id_here(x) by {
            if l1.holds_index(x.index as int) { lemma_at_view_holds(l1, x.index as int); lemma_at_view_holds(l0, x.index as int); }
        }
        assert(post.alpha() == pre.alpha());
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog()); Engine::lemma_same_tl_grows(pre, post); Engine::lemma_resp_ok_kept(pre, post);   // [O10-13]
    }

    /// [O4-5] A new snapshot, a new purge target or the io's snapshot flags keep the invariant when the clause on
    /// the snapshot and the target holds after.
    pub(crate) proof fn lemma_inv_snap_change(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { io_state: post.state.io_state, snapshot_meta: post.state.snapshot_meta, purge_upto: post.state.purge_upto, ..pre.state }, output: post.output, ..pre }),
            post.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted,
            post.state.io_state.apply_progress.accepted == pre.state.io_state.apply_progress.accepted,
            post.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            post.state.io_state.log_progress.flushed == pre.state.io_state.log_progress.flushed,   // [OCH-12]
            out_frame(pre.output, post.output),
            post.state.snap_in(),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog()); Engine::lemma_same_tl_grows(pre, post); Engine::lemma_resp_ok_kept(pre, post);   // [O10-13]
    }
}

} // verus!
