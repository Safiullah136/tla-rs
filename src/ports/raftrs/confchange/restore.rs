//! Port of raft-rs `src/confchange/restore.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// TODO: remove following line
#![allow(dead_code)]

use super::changer::{simple_gated, enter_joint_gated, MapChangeType};
use crate::ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType, ConfState};
use crate::ports::raftrs::tracker::ProgressTracker;
use crate::ports::raftrs::Result;
use vstd::prelude::*;
use crate::ports::raftrs::tracker::{fresh_progress_ok, Progress, applied_changes, lemma_applied_changes_shape, changes_shape, last_map_change};
use crate::ports::raftrs::alpha::{ids_of, adds_of, removes_of, learners_of, last_change, gated_singles};
use crate::ports::raftrs::coupling::{cs_shape_ok, cs_ids_nonzero};
use crate::ports::raftrs::shims::vec_subrange_clone;
use crate::ports::raftrs::errors::Error;

verus! {

// ---------------------------------------------------------------
// [A11-2] The two slices `to_conf_change_single` builds, as sequences
// ---------------------------------------------------------------

/// A single change of one node.
pub open spec fn single(id: u64, ty: ConfChangeType) -> ConfChangeSingle {
    ConfChangeSingle { change_type: ty, node_id: id }
}

/// The same change for every id of a run.
pub open spec fn singles(ids: Seq<u64>, ty: ConfChangeType) -> Seq<ConfChangeSingle> {
    ids.map_values(|id: u64| single(id, ty))
}

/// The `outgoing` slice: the outgoing voters, each added.
pub open spec fn outgoing_singles(cs: ConfState) -> Seq<ConfChangeSingle> {
    singles(cs.voters_outgoing@, ConfChangeType::AddNode)
}

/// The `incoming` slice: the outgoing voters removed, the voters added, the
/// learners and the staged learners added as learners.
pub open spec fn incoming_singles(cs: ConfState) -> Seq<ConfChangeSingle> {
    singles(cs.voters_outgoing@, ConfChangeType::RemoveNode)
        + singles(cs.voters@, ConfChangeType::AddNode)
        + singles(cs.learners@, ConfChangeType::AddLearnerNode)
        + singles(cs.learners_next@, ConfChangeType::AddLearnerNode)
}

/// Translates a conf state into 1) a slice of operations creating first the config that
/// will become the outgoing one, and then the incoming one, and b) another slice that,
/// when applied to the config resulted from 1), represents the ConfState.
// [A11-2] Verified. [port, T3] the four `for id in cs.get_*()` loops as index loops; raft-proto's
// `new_conf_change_single` (outside Verus) as the two-field literal it builds.
fn to_conf_change_single(cs: &ConfState) -> (r: (Vec<ConfChangeSingle>, Vec<ConfChangeSingle>))
    ensures r.0@ == outgoing_singles(*cs), r.1@ == incoming_singles(*cs),
{
    // Example to follow along this code:
    // voters=(1 2 3) learners=(5) outgoing=(1 2 4 6) learners_next=(4)
    //
    // This means that before entering the joint config, the configuration
    // had voters (1 2 4 6) and perhaps some learners that are already gone.
    // The new set of voters is (1 2 3), i.e. (1 2) were kept around, and (4 6)
    // are no longer voters; however 4 is poised to become a learner upon leaving
    // the joint state.
    // We can't tell whether 5 was a learner before entering the joint config,
    // but it doesn't matter (we'll pretend that it wasn't).
    //
    // The code below will construct
    // outgoing = add 1; add 2; add 4; add 6
    // incoming = remove 1; remove 2; remove 4; remove 6
    //            add 1;    add 2;    add 3;
    //            add-learner 5;
    //            add-learner 4;
    //
    // So, when starting with an empty config, after applying 'outgoing' we have
    //
    //   quorum=(1 2 4 6)
    //
    // From which we enter a joint state via 'incoming'
    //
    //   quorum=(1 2 3)&&(1 2 4 6) learners=(5) learners_next=(4)
    //
    // as desired.
    let mut incoming: Vec<ConfChangeSingle> = Vec::new();
    let mut outgoing: Vec<ConfChangeSingle> = Vec::new();
    let mut i: usize = 0;
    while i < cs.voters_outgoing.len()
        invariant i <= cs.voters_outgoing.len(),
            outgoing@ == singles(cs.voters_outgoing@.take(i as int), ConfChangeType::AddNode),
            incoming@ == singles(cs.voters_outgoing@.take(i as int), ConfChangeType::RemoveNode),
        decreases cs.voters_outgoing.len() - i,
    {
        let id = cs.voters_outgoing[i];
        // If there are outgoing voters, first add them one by one so that the
        // (non-joint) config has them all.
        outgoing.push(ConfChangeSingle { change_type: ConfChangeType::AddNode, node_id: id });
        // We're done constructing the outgoing slice, now on to the incoming one
        // (first, we'll remove all of the outgoing voters).
        incoming.push(ConfChangeSingle { change_type: ConfChangeType::RemoveNode, node_id: id });
        proof {
            assert(cs.voters_outgoing@.take(i as int + 1) =~= cs.voters_outgoing@.take(i as int).push(id));
            assert(singles(cs.voters_outgoing@.take(i as int + 1), ConfChangeType::AddNode)
                =~= singles(cs.voters_outgoing@.take(i as int), ConfChangeType::AddNode).push(single(id, ConfChangeType::AddNode)));
            assert(singles(cs.voters_outgoing@.take(i as int + 1), ConfChangeType::RemoveNode)
                =~= singles(cs.voters_outgoing@.take(i as int), ConfChangeType::RemoveNode).push(single(id, ConfChangeType::RemoveNode)));
        }
        i += 1;
    }
    proof {
        assert(cs.voters_outgoing@.take(cs.voters_outgoing@.len() as int) =~= cs.voters_outgoing@);
    }
    let ghost base0 = incoming@;
    // Then we'll add the incoming voters and learners.
    let mut i: usize = 0;
    while i < cs.voters.len()
        invariant i <= cs.voters.len(),
            incoming@ == base0 + singles(cs.voters@.take(i as int), ConfChangeType::AddNode),
        decreases cs.voters.len() - i,
    {
        let id = cs.voters[i];
        incoming.push(ConfChangeSingle { change_type: ConfChangeType::AddNode, node_id: id });
        proof {
            assert(cs.voters@.take(i as int + 1) =~= cs.voters@.take(i as int).push(id));
            assert(base0 + singles(cs.voters@.take(i as int + 1), ConfChangeType::AddNode)
                =~= (base0 + singles(cs.voters@.take(i as int), ConfChangeType::AddNode)).push(single(id, ConfChangeType::AddNode)));
        }
        i += 1;
    }
    proof { assert(cs.voters@.take(cs.voters@.len() as int) =~= cs.voters@); }
    let ghost base1 = incoming@;
    let mut i: usize = 0;
    while i < cs.learners.len()
        invariant i <= cs.learners.len(),
            incoming@ == base1 + singles(cs.learners@.take(i as int), ConfChangeType::AddLearnerNode),
        decreases cs.learners.len() - i,
    {
        let id = cs.learners[i];
        incoming.push(ConfChangeSingle { change_type: ConfChangeType::AddLearnerNode, node_id: id });
        proof {
            assert(cs.learners@.take(i as int + 1) =~= cs.learners@.take(i as int).push(id));
            assert(base1 + singles(cs.learners@.take(i as int + 1), ConfChangeType::AddLearnerNode)
                =~= (base1 + singles(cs.learners@.take(i as int), ConfChangeType::AddLearnerNode)).push(single(id, ConfChangeType::AddLearnerNode)));
        }
        i += 1;
    }
    proof { assert(cs.learners@.take(cs.learners@.len() as int) =~= cs.learners@); }
    let ghost base2 = incoming@;
    // Same for LearnersNext; these are nodes we want to be learners but which
    // are currently voters in the outgoing config.
    let mut i: usize = 0;
    while i < cs.learners_next.len()
        invariant i <= cs.learners_next.len(),
            incoming@ == base2 + singles(cs.learners_next@.take(i as int), ConfChangeType::AddLearnerNode),
        decreases cs.learners_next.len() - i,
    {
        let id = cs.learners_next[i];
        incoming.push(ConfChangeSingle { change_type: ConfChangeType::AddLearnerNode, node_id: id });
        proof {
            assert(cs.learners_next@.take(i as int + 1) =~= cs.learners_next@.take(i as int).push(id));
            assert(base2 + singles(cs.learners_next@.take(i as int + 1), ConfChangeType::AddLearnerNode)
                =~= (base2 + singles(cs.learners_next@.take(i as int), ConfChangeType::AddLearnerNode)).push(single(id, ConfChangeType::AddLearnerNode)));
        }
        i += 1;
    }
    proof {
        assert(cs.learners_next@.take(cs.learners_next@.len() as int) =~= cs.learners_next@);
        assert(incoming@ =~= incoming_singles(*cs));
    }
    (outgoing, incoming)
}

// ---------------------------------------------------------------
// [A11-2] What the slices say, change by change
// ---------------------------------------------------------------

/// The ids of a run are the run's.
pub proof fn lemma_ids_of_singles(ids: Seq<u64>, ty: ConfChangeType)
    ensures ids_of(singles(ids, ty)) == ids.to_set(),
{
    assert(singles(ids, ty).map_values(|c: ConfChangeSingle| c.node_id) =~= ids);
}

/// The ids of a concatenation.
pub proof fn lemma_ids_of_add(a: Seq<ConfChangeSingle>, b: Seq<ConfChangeSingle>)
    ensures ids_of(a + b) == ids_of(a).union(ids_of(b)),
{
    assert((a + b).map_values(|c: ConfChangeSingle| c.node_id)
        =~= a.map_values(|c: ConfChangeSingle| c.node_id) + b.map_values(|c: ConfChangeSingle| c.node_id));
    vstd::seq_lib::seq_to_set_distributes_over_add(a.map_values(|c: ConfChangeSingle| c.node_id), b.map_values(|c: ConfChangeSingle| c.node_id));
}

/// The last change of an id in a homogeneous run: the run's, if the id is in it.
pub proof fn lemma_last_change_singles(ids: Seq<u64>, ty: ConfChangeType, id: u64)
    ensures last_change(singles(ids, ty), id) == (if ids.contains(id) { Some(ty) } else { None::<ConfChangeType> }),
    decreases ids.len(),
{
    let s = singles(ids, ty);
    if ids.len() == 0 {
        assert(!ids.contains(id));
    } else {
        assert(s.drop_last() =~= singles(ids.drop_last(), ty));
        lemma_last_change_singles(ids.drop_last(), ty, id);
        if ids.last() == id {
            assert(ids.contains(id));
        } else {
            assert(ids.contains(id) == ids.drop_last().contains(id)) by {
                if ids.contains(id) {
                    let k = choose|k: int| 0 <= k < ids.len() && ids[k] == id;
                    assert(ids.drop_last()[k] == id);
                }
                if ids.drop_last().contains(id) {
                    let k = choose|k: int| 0 <= k < ids.drop_last().len() && ids.drop_last()[k] == id;
                    assert(ids[k] == id);
                }
            }
        }
    }
}

/// The last change of an id in a concatenation: the second part's when it names the id.
pub proof fn lemma_last_change_add(a: Seq<ConfChangeSingle>, b: Seq<ConfChangeSingle>, id: u64)
    ensures last_change(a + b, id) == (if ids_of(b).contains(id) { last_change(b, id) } else { last_change(a, id) }),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(!ids_of(b).contains(id));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_last_change_add(a, b.drop_last(), id);
        let bm = b.map_values(|c: ConfChangeSingle| c.node_id);
        let bdm = b.drop_last().map_values(|c: ConfChangeSingle| c.node_id);
        assert(bdm =~= bm.drop_last());
        if b.last().node_id == id {
            assert(bm[bm.len() - 1] == id);
            assert(ids_of(b).contains(id));
        } else {
            assert(ids_of(b).contains(id) == ids_of(b.drop_last()).contains(id)) by {
                if ids_of(b).contains(id) {
                    let k = choose|k: int| 0 <= k < bm.len() && bm[k] == id;
                    assert(k < bm.len() - 1);
                    assert(bdm[k] == id);
                }
                if ids_of(b.drop_last()).contains(id) {
                    let k = choose|k: int| 0 <= k < bdm.len() && bdm[k] == id;
                    assert(bm[k] == id);
                }
            }
        }
    }
}

/// What `incoming` says of an id: a learner (staged or not) is added as a learner,
/// a voter is added, an outgoing voter that is neither is removed.
pub proof fn lemma_incoming_facts(cs: ConfState)
    ensures
        ids_of(incoming_singles(cs)) == cs.voters_outgoing@.to_set().union(cs.voters@.to_set()).union(cs.learners@.to_set()).union(cs.learners_next@.to_set()),
        forall|id: u64| #[trigger] last_change(incoming_singles(cs), id) == (
            if cs.learners@.contains(id) || cs.learners_next@.contains(id) { Some(ConfChangeType::AddLearnerNode) }
            else if cs.voters@.contains(id) { Some(ConfChangeType::AddNode) }
            else if cs.voters_outgoing@.contains(id) { Some(ConfChangeType::RemoveNode) }
            else { None::<ConfChangeType> }),
{
    let r = singles(cs.voters_outgoing@, ConfChangeType::RemoveNode);
    let a = singles(cs.voters@, ConfChangeType::AddNode);
    let l = singles(cs.learners@, ConfChangeType::AddLearnerNode);
    let n = singles(cs.learners_next@, ConfChangeType::AddLearnerNode);
    lemma_ids_of_singles(cs.voters_outgoing@, ConfChangeType::RemoveNode);
    lemma_ids_of_singles(cs.voters@, ConfChangeType::AddNode);
    lemma_ids_of_singles(cs.learners@, ConfChangeType::AddLearnerNode);
    lemma_ids_of_singles(cs.learners_next@, ConfChangeType::AddLearnerNode);
    lemma_ids_of_add(r, a);
    lemma_ids_of_add(r + a, l);
    lemma_ids_of_add(r + a + l, n);
    assert forall|id: u64| #[trigger] last_change(incoming_singles(cs), id) == (
            if cs.learners@.contains(id) || cs.learners_next@.contains(id) { Some(ConfChangeType::AddLearnerNode) }
            else if cs.voters@.contains(id) { Some(ConfChangeType::AddNode) }
            else if cs.voters_outgoing@.contains(id) { Some(ConfChangeType::RemoveNode) }
            else { None::<ConfChangeType> }) by {
        lemma_last_change_add(r + a + l, n, id);
        lemma_last_change_add(r + a, l, id);
        lemma_last_change_add(r, a, id);
        lemma_last_change_singles(cs.voters_outgoing@, ConfChangeType::RemoveNode, id);
        lemma_last_change_singles(cs.voters@, ConfChangeType::AddNode, id);
        lemma_last_change_singles(cs.learners@, ConfChangeType::AddLearnerNode, id);
        lemma_last_change_singles(cs.learners_next@, ConfChangeType::AddLearnerNode, id);
    }
}

/// Every id a well-shaped, zero-free `ConfState` names is a node.
pub proof fn lemma_incoming_gated(cs: ConfState)
    requires cs_ids_nonzero(cs),
    ensures gated_singles(incoming_singles(cs)),
        forall|k: int| 0 <= k < outgoing_singles(cs).len() ==> (#[trigger] outgoing_singles(cs)[k]).node_id != 0,
{
    lemma_incoming_facts(cs);
    assert forall|k: int| 0 <= k < incoming_singles(cs).len() implies (#[trigger] incoming_singles(cs)[k]).node_id != 0 by {
        let id = incoming_singles(cs)[k].node_id;
        assert(incoming_singles(cs).map_values(|c: ConfChangeSingle| c.node_id)[k] == id);
        assert(ids_of(incoming_singles(cs)).contains(id));
    }
}

/// A prefix grown by one: its set gains the element.
pub proof fn lemma_take_to_set_push(ids: Seq<u64>, k: int)
    requires 0 <= k < ids.len(),
    ensures ids.take(k + 1).to_set() == ids.take(k).to_set().insert(ids[k]),
{
    assert(ids.take(k + 1) =~= ids.take(k).push(ids[k]));
    ids.take(k).lemma_push_to_set_commute(ids[k]);
}

/// A prefix's set lies inside the run's.
pub proof fn lemma_take_subset(ids: Seq<u64>, j: int)
    requires 0 <= j <= ids.len(),
    ensures ids.take(j).to_set().subset_of(ids.to_set()),
{
    assert forall|x: u64| #[trigger] ids.take(j).to_set().contains(x) implies ids.to_set().contains(x) by {
        let i = choose|i: int| 0 <= i < ids.take(j).len() && ids.take(j)[i] == x;
        assert(ids[i] == x);
    }
}

/// The empty prefix has the empty set.
pub proof fn lemma_take0_empty(ids: Seq<u64>)
    ensures ids.take(0).to_set() == Set::<u64>::empty(),
{
    assert(ids.take(0).to_set() =~= Set::<u64>::empty());
}

/// A run whose set is non-empty has an element.
pub proof fn lemma_nonempty(ids: Seq<u64>)
    requires ids.to_set().len() > 0,
    ensures ids.len() > 0,
{
    if ids.len() == 0 { assert(ids.to_set() =~= Set::<u64>::empty()); }
}

/// The tracker's shape during a restore: a stable configuration whose voters and
/// learners are prefixes of two disjoint runs, with a progress for each of them.
proof fn lemma_shape_prefix(t: ProgressTracker, vs: Seq<u64>, vi: int, ls: Seq<u64>, li: int)
    requires
        ls.to_set().disjoint(vs.to_set()),
        0 <= vi <= vs.len(), 0 <= li <= ls.len(),
        t.conf.voters.incoming_view() == vs.take(vi).to_set(),
        t.conf.learners@ == ls.take(li).to_set(),
        t.conf.voters.outgoing_view() == Set::<u64>::empty(),
        t.conf.learners_next@ == Set::<u64>::empty(),
        !t.conf.auto_leave,
        t.progress@.dom() == t.conf.voters.incoming_view().union(t.conf.learners@),
    ensures t.conf_shape_ok(),
{
    lemma_take_subset(vs, vi);
    lemma_take_subset(ls, li);
    assert(t.tracked_ids() =~= t.progress@.dom());
    assert forall|x: u64| t.conf.learners@.contains(x) implies !t.conf.voters.incoming_view().contains(x) && !t.conf.voters.outgoing_view().contains(x) by {
        assert(ls.to_set().contains(x));
    }
}

/// A run applied one change at a time from an empty, stable configuration: the
/// voters added are the run's prefix (a change of one voter, `simple_gated`).
proof fn lemma_one_add(m0: Map<u64, Progress>, m1: Map<u64, Progress>, changes: Seq<(u64, MapChangeType)>, id: u64, next_idx: u64)
    requires
        applied_changes(m0, m1, changes, next_idx),
        changes == (if m0.dom().contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] }),
        forall|x: u64| #[trigger] m0.contains_key(x) ==> fresh_progress_ok(m0[x], next_idx),
    ensures
        m1.dom() == m0.dom().insert(id),
        forall|x: u64| #[trigger] m1.contains_key(x) ==> fresh_progress_ok(m1[x], next_idx),
{
    lemma_applied_changes_shape(m0, m1, changes, next_idx);
    reveal_with_fuel(last_map_change, 3);
    if changes.len() > 0 {
        assert(changes.skip(1) =~= Seq::<(u64, MapChangeType)>::empty());
        assert(changes[0] == (id, MapChangeType::Add));
        assert forall|x: u64| #[trigger] last_map_change(Seq::<(u64, MapChangeType)>::empty(), x) is None by {}
    }
    if m0.dom().contains(id) {
        assert forall|x: u64| #[trigger] m1.contains_key(x) implies m0.contains_key(x) && m1[x] == m0[x] by {}
        assert(m1.dom() =~= m0.dom().insert(id));
    } else {
        assert(last_map_change(changes, id) == Some(MapChangeType::Add));
        assert forall|x: u64| x != id implies #[trigger] last_map_change(changes, x) is None by {}
        assert(m1.dom() =~= m0.dom().insert(id));
    }
}

/// Restore takes a Changer (which must represent an empty configuration), and runs a
/// sequence of changes enacting the configuration described in the ConfState.
///
/// TODO(jay) find a way to only take `ProgressMap` instead of a whole tracker.
// [A11-2] Verified: from an empty tracker, the configuration the `ConfState` describes,
// with a fresh progress for every node of it, which the Changer's steps never refuse for
// a well-shaped, zero-free `ConfState`. [port, T3] the `?`s as matches (through the
// gated wrappers, as everywhere), the `for` loops as index loops, `&[i]` as a one-element
// vector.
pub fn restore(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> (r: Result<()>)
    requires
        old(tracker).wf(), next_idx >= 1,
        old(tracker).progress@ == Map::<u64, Progress>::empty(),
        old(tracker).conf.voters.incoming_view() == Set::<u64>::empty(),
        old(tracker).conf.voters.outgoing_view() == Set::<u64>::empty(),
        old(tracker).conf.learners@ == Set::<u64>::empty(),
        old(tracker).conf.learners_next@ == Set::<u64>::empty(),
        !old(tracker).conf.auto_leave,
        cs_shape_ok(*cs), cs_ids_nonzero(*cs),
    ensures
        r is Ok, tracker.wf(),
        tracker.max_inflight == old(tracker).max_inflight,
        tracker.group_commit == old(tracker).group_commit,
        tracker.votes == old(tracker).votes,
        tracker.conf.voters.incoming_view() == cs.voters@.to_set(),
        tracker.conf.voters.outgoing_view() == cs.voters_outgoing@.to_set(),
        tracker.conf.learners@ == cs.learners@.to_set(),
        tracker.conf.learners_next@ == cs.learners_next@.to_set(),
        tracker.conf.auto_leave == cs.auto_leave,
        tracker.progress@.dom() == tracker.tracked_ids(),
        forall|id: u64| #[trigger] tracker.progress@.contains_key(id) ==> fresh_progress_ok(tracker.progress@[id], next_idx),
        tracker.conf_shape_ok(),
{
    let (outgoing, incoming) = to_conf_change_single(cs);
    let ghost inc0 = incoming@;
    proof { lemma_incoming_gated(*cs); lemma_incoming_facts(*cs); }
    let nv = cs.voters.len();
    let no = cs.voters_outgoing.len();
    if outgoing.is_empty() {
        // a stable configuration: `incoming` is the voters, then the learners (the
        // staged learners are empty: `cs_shape_ok`)
        proof {
            assert(cs.voters_outgoing@.len() == 0);
            assert(cs.learners_next@.len() == 0) by {
                if cs.learners_next@.len() > 0 { assert(cs.learners_next@.to_set().contains(cs.learners_next@[0])); }
            }
            assert(incoming@ =~= singles(cs.voters@, ConfChangeType::AddNode) + singles(cs.learners@, ConfChangeType::AddLearnerNode));
        }
        let mut k: usize = 0;
        while k < incoming.len()
            invariant
                tracker.wf(), next_idx >= 1, k <= incoming.len(),
                incoming@ == inc0, inc0 == incoming_singles(*cs), cs_shape_ok(*cs), cs_ids_nonzero(*cs),
                cs.voters_outgoing@.len() == 0, cs.learners_next@.len() == 0, nv == cs.voters@.len(),
                inc0 == singles(cs.voters@, ConfChangeType::AddNode) + singles(cs.learners@, ConfChangeType::AddLearnerNode),
                tracker.max_inflight == old(tracker).max_inflight,
                tracker.group_commit == old(tracker).group_commit,
                tracker.votes == old(tracker).votes,
                tracker.conf.voters.outgoing_view() == Set::<u64>::empty(),
                tracker.conf.learners_next@ == Set::<u64>::empty(),
                !tracker.conf.auto_leave,
                k <= nv ==> tracker.conf.voters.incoming_view() == cs.voters@.take(k as int).to_set() && tracker.conf.learners@ == Set::<u64>::empty(),
                k > nv ==> tracker.conf.voters.incoming_view() == cs.voters@.to_set() && tracker.conf.learners@ == cs.learners@.take(k as int - nv).to_set(),
                tracker.progress@.dom() == tracker.conf.voters.incoming_view().union(tracker.conf.learners@),
                forall|id: u64| #[trigger] tracker.progress@.contains_key(id) ==> fresh_progress_ok(tracker.progress@[id], next_idx),
            decreases incoming.len() - k,
        {
            let one = vec_subrange_clone(&incoming, k, k + 1);
            let ghost s = inc0[k as int];
            proof {
                assert(one@[0] == s);
                assert(s.node_id != 0);
                lemma_take0_empty(cs.learners@);
                if k <= nv {
                    lemma_shape_prefix(*tracker, cs.voters@, k as int, cs.learners@, 0);
                } else {
                    assert(cs.voters@.take(nv as int) =~= cs.voters@);
                    lemma_shape_prefix(*tracker, cs.voters@, nv as int, cs.learners@, k as int - nv);
                }
                assert(tracker.conf_shape_ok());
                if k < nv {
                    assert(s == single(cs.voters@[k as int], ConfChangeType::AddNode));
                } else {
                    assert(s == single(cs.learners@[k as int - nv], ConfChangeType::AddLearnerNode));
                    // a learner is no voter: the voters stay non-empty without it
                    lemma_nonempty(cs.voters@);
                    assert(cs.voters@.take(nv as int) =~= cs.voters@);
                    assert(tracker.conf.voters.incoming_view() == cs.voters@.to_set());
                    assert(cs.voters@.to_set().contains(cs.voters@[0]));
                    assert(!cs.voters@.to_set().contains(s.node_id));
                    assert(tracker.conf.voters.incoming_view().remove(s.node_id) =~= tracker.conf.voters.incoming_view());
                    assert(tracker.conf.voters.incoming_view().remove(s.node_id).contains(cs.voters@[0]));
                    assert(tracker.conf.voters.incoming_view().remove(s.node_id) != Set::<u64>::empty());
                }
            }
            let (cfg, changes) = match simple_gated(tracker, one.as_slice()) {
                Ok(x) => x,
                Err(e) => { proof { assert(false); } return Err(e); }
            };
            let ghost m0 = tracker.progress@;
            let ghost dom0 = tracker.progress@.dom();
            let ghost inc_k = tracker.conf.voters.incoming_view();
            let ghost l_k = tracker.conf.learners@;
            tracker.apply_conf(cfg, changes, next_idx);
            proof {
                let id = s.node_id;
                if k < nv {
                    lemma_take_to_set_push(cs.voters@, k as int);
                    assert(cfg.voters.incoming_view() == inc_k.insert(id));
                    assert(cfg.learners@ =~= Set::<u64>::empty());
                    assert(dom0.contains(id) == inc_k.contains(id));
                    lemma_one_add(m0, tracker.progress@, changes@, id, next_idx);
                    assert(tracker.progress@.dom() =~= cfg.voters.incoming_view().union(cfg.learners@));
                } else {
                    lemma_take_to_set_push(cs.learners@, k as int - nv);
                    lemma_take0_empty(cs.learners@);
                    assert(cs.voters@.take(nv as int) =~= cs.voters@);
                    if l_k.contains(id) {
                        assert(changes@.len() == 0);
                        lemma_applied_changes_shape(m0, tracker.progress@, changes@, next_idx);
                        assert(tracker.progress@ =~= m0);
                        assert(l_k.insert(id) =~= l_k);
                    } else {
                        assert(cfg.voters.incoming_view() =~= inc_k);
                        assert(cfg.learners@ == l_k.insert(id));
                        assert(!dom0.contains(id));
                        lemma_one_add(m0, tracker.progress@, changes@, id, next_idx);
                        assert(tracker.progress@.dom() =~= cfg.voters.incoming_view().union(cfg.learners@));
                    }
                }
            }
            k += 1;
        }
        proof {
            assert(cs.voters@.take(nv as int) =~= cs.voters@);
            if incoming@.len() > nv {
                assert(cs.learners@.take(incoming@.len() as int - nv) =~= cs.learners@);
            } else {
                assert(cs.learners@.len() == 0);
                assert(cs.learners@.to_set() =~= Set::<u64>::empty());
            }
            assert(tracker.conf.learners_next@ =~= cs.learners_next@.to_set());
            assert(cs.voters_outgoing@.to_set() =~= Set::<u64>::empty());
            assert(tracker.conf.voters.outgoing_view() =~= cs.voters_outgoing@.to_set());
            assert(tracker.progress@.dom() =~= tracker.tracked_ids());
        }
    } else {
        // a joint configuration: the outgoing voters first, one by one, then the joint entry
        let mut k: usize = 0;
        while k < outgoing.len()
            invariant
                tracker.wf(), next_idx >= 1, k <= outgoing.len(),
                outgoing@ == outgoing_singles(*cs), cs_shape_ok(*cs), cs_ids_nonzero(*cs), no == cs.voters_outgoing@.len(),
                tracker.max_inflight == old(tracker).max_inflight,
                tracker.group_commit == old(tracker).group_commit,
                tracker.votes == old(tracker).votes,
                tracker.conf.voters.outgoing_view() == Set::<u64>::empty(),
                tracker.conf.learners@ == Set::<u64>::empty(),
                tracker.conf.learners_next@ == Set::<u64>::empty(),
                !tracker.conf.auto_leave,
                tracker.conf.voters.incoming_view() == cs.voters_outgoing@.take(k as int).to_set(),
                tracker.progress@.dom() == tracker.conf.voters.incoming_view(),
                forall|id: u64| #[trigger] tracker.progress@.contains_key(id) ==> fresh_progress_ok(tracker.progress@[id], next_idx),
            decreases outgoing.len() - k,
        {
            let one = vec_subrange_clone(&outgoing, k, k + 1);
            let ghost s = outgoing_singles(*cs)[k as int];
            proof {
                assert(one@[0] == s);
                assert(s == single(cs.voters_outgoing@[k as int], ConfChangeType::AddNode));
                assert(s.node_id != 0);
                lemma_take0_empty(Seq::<u64>::empty());
                assert(tracker.progress@.dom() =~= tracker.conf.voters.incoming_view().union(tracker.conf.learners@));
                lemma_shape_prefix(*tracker, cs.voters_outgoing@, k as int, Seq::<u64>::empty(), 0);
                assert(tracker.conf_shape_ok());
            }
            let (cfg, changes) = match simple_gated(tracker, one.as_slice()) {
                Ok(x) => x,
                Err(e) => { proof { assert(false); } return Err(e); }
            };
            let ghost m0 = tracker.progress@;
            let ghost inc_k = tracker.conf.voters.incoming_view();
            tracker.apply_conf(cfg, changes, next_idx);
            proof {
                let id = s.node_id;
                lemma_take_to_set_push(cs.voters_outgoing@, k as int);
                assert(cfg.voters.incoming_view() == inc_k.insert(id));
                assert(cfg.learners@ =~= Set::<u64>::empty());
                lemma_one_add(m0, tracker.progress@, changes@, id, next_idx);
            }
            k += 1;
        }
        proof {
            assert(cs.voters_outgoing@.take(no as int) =~= cs.voters_outgoing@);
            lemma_take0_empty(Seq::<u64>::empty());
            assert(tracker.progress@.dom() =~= tracker.conf.voters.incoming_view().union(tracker.conf.learners@));
            lemma_shape_prefix(*tracker, cs.voters_outgoing@, no as int, Seq::<u64>::empty(), 0);
            assert(tracker.conf_shape_ok());
            // the joint entry is accepted: a stable, non-empty configuration, and the voters it leaves are the new ones
            assert(cs.voters_outgoing@.to_set().contains(cs.voters_outgoing@[0]));
            lemma_nonempty(cs.voters@);
            assert(cs.voters@.to_set().contains(cs.voters@[0]));
        }
        let ghost out = cs.voters_outgoing@.to_set();
        let ghost vs = cs.voters@.to_set();
        let ghost ls = cs.learners@.to_set();
        let ghost ln = cs.learners_next@.to_set();
        proof {
            // adds, removes and learners of `incoming`, from its last changes
            assert(adds_of(inc0) =~= vs) by {
                assert forall|id: u64| #[trigger] adds_of(inc0).contains(id) implies vs.contains(id) by {}
                assert forall|id: u64| #[trigger] vs.contains(id) implies adds_of(inc0).contains(id) by {
                    assert(!ls.contains(id) && !ln.contains(id));
                }
            }
            assert(learners_of(inc0) =~= ls.union(ln));
            assert(out.difference(removes_of(inc0)).union(adds_of(inc0)) =~= vs) by {
                assert forall|id: u64| #[trigger] out.difference(removes_of(inc0)).contains(id) implies vs.contains(id) by {
                    assert(ids_of(inc0).contains(id));
                }
            }
        }
        let (cfg, changes) = match enter_joint_gated(tracker, cs.auto_leave, incoming.as_slice()) {
            Ok(x) => x,
            Err(e) => { proof { assert(false); } return Err(e); }
        };
        let ghost m0 = tracker.progress@;
        tracker.apply_conf(cfg, changes, next_idx);
        proof {
            lemma_applied_changes_shape(m0, tracker.progress@, changes@, next_idx);
            assert(cfg.voters.incoming_view() =~= vs);
            assert(cfg.voters.outgoing_view() == out);
            assert(cfg.learners@ =~= ls) by {
                assert(cfg.learners@ == Set::<u64>::empty().filter(|id: u64| last_change(inc0, id) != Some(ConfChangeType::AddNode)
                        && last_change(inc0, id) != Some(ConfChangeType::RemoveNode)).union(learners_of(inc0).difference(out)));
                assert forall|id: u64| #[trigger] cfg.learners@.contains(id) implies ls.contains(id) by {}
                assert forall|id: u64| #[trigger] ls.contains(id) implies cfg.learners@.contains(id) by {
                    assert(learners_of(inc0).contains(id));
                    assert(!out.contains(id));
                }
            }
            assert(cfg.learners_next@ =~= ln) by {
                assert forall|id: u64| #[trigger] ln.contains(id) implies cfg.learners_next@.contains(id) by {
                    assert(learners_of(inc0).contains(id));
                    assert(out.contains(id));
                }
            }
            // the table: every node of the new configuration gets a progress, the outgoing
            // voters keep theirs, and nothing is removed
            assert forall|id: u64| #[trigger] tracker.progress@.contains_key(id) implies fresh_progress_ok(tracker.progress@[id], next_idx) by {
                match last_map_change(changes@, id) {
                    Some(MapChangeType::Add) => {}
                    Some(MapChangeType::Remove) => { assert(false); }
                    None => { assert(m0.contains_key(id)); }
                }
            }
            assert(tracker.progress@.dom() =~= tracker.tracked_ids()) by {
                assert forall|id: u64| #[trigger] tracker.progress@.contains_key(id) implies tracker.tracked_ids().contains(id) by {
                    match last_map_change(changes@, id) {
                        Some(MapChangeType::Add) => {}
                        Some(MapChangeType::Remove) => { assert(false); }
                        None => {}
                    }
                }
                assert forall|id: u64| #[trigger] tracker.tracked_ids().contains(id) implies tracker.progress@.contains_key(id) by {
                    if out.contains(id) {
                        assert(last_map_change(changes@, id) is None);
                    } else {
                        assert(last_map_change(changes@, id) == Some(MapChangeType::Add));
                    }
                }
            }
        }
    }
    Ok(())
}

/// [A10] `restore` for the verified region. [A11-2] Now a plain call: the body above
/// is verified (the contract is unchanged, plus the zero-free requirement its
/// Changer steps need).
pub fn restore_gated(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> (r: Result<()>)
    requires
        old(tracker).wf(), next_idx >= 1,
        old(tracker).progress@ == Map::<u64, Progress>::empty(),
        old(tracker).conf.voters.incoming_view() == Set::<u64>::empty(),
        old(tracker).conf.voters.outgoing_view() == Set::<u64>::empty(),
        old(tracker).conf.learners@ == Set::<u64>::empty(),
        old(tracker).conf.learners_next@ == Set::<u64>::empty(),
        !old(tracker).conf.auto_leave,
        cs_shape_ok(*cs), cs_ids_nonzero(*cs),
    ensures
        r is Ok, tracker.wf(),
        tracker.max_inflight == old(tracker).max_inflight,
        tracker.group_commit == old(tracker).group_commit,
        tracker.votes == old(tracker).votes,
        tracker.conf.voters.incoming_view() == cs.voters@.to_set(),
        tracker.conf.voters.outgoing_view() == cs.voters_outgoing@.to_set(),
        tracker.conf.learners@ == cs.learners@.to_set(),
        tracker.conf.learners_next@ == cs.learners_next@.to_set(),
        tracker.conf.auto_leave == cs.auto_leave,
        tracker.progress@.dom() == tracker.tracked_ids(),
        forall|id: u64| #[trigger] tracker.progress@.contains_key(id) ==> fresh_progress_ok(tracker.progress@[id], next_idx),
        tracker.conf_shape_ok(),
{
    restore(tracker, next_idx, cs)
}

} // verus!
