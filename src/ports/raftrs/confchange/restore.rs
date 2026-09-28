//! Port of raft-rs `src/confchange/restore.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// TODO: remove following line
#![allow(dead_code)]

use super::changer::Changer;
use crate::ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType, ConfState};
use crate::ports::raftrs::tracker::ProgressTracker;
use crate::ports::raftrs::Result;
use vstd::prelude::*;
use crate::ports::raftrs::tracker::{fresh_progress_ok, Progress};

/// Translates a conf state into 1) a slice of operations creating first the config that
/// will become the outgoing one, and then the incoming one, and b) another slice that,
/// when applied to the config resulted from 1), represents the ConfState.
fn to_conf_change_single(cs: &ConfState) -> (Vec<ConfChangeSingle>, Vec<ConfChangeSingle>) {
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
    let mut incoming = Vec::new();
    let mut outgoing = Vec::new();
    for id in cs.get_voters_outgoing() {
        // If there are outgoing voters, first add them one by one so that the
        // (non-joint) config has them all.
        outgoing.push(crate::ports::raftrs::shims::raft_proto::new_conf_change_single(
            *id,
            ConfChangeType::AddNode,
        ));
    }

    // We're done constructing the outgoing slice, now on to the incoming one
    // (which will apply on top of the config created by the outgoing slice).

    // First, we'll remove all of the outgoing voters.
    for id in cs.get_voters_outgoing() {
        incoming.push(crate::ports::raftrs::shims::raft_proto::new_conf_change_single(
            *id,
            ConfChangeType::RemoveNode,
        ));
    }
    // Then we'll add the incoming voters and learners.
    for id in cs.get_voters() {
        incoming.push(crate::ports::raftrs::shims::raft_proto::new_conf_change_single(
            *id,
            ConfChangeType::AddNode,
        ));
    }
    for id in cs.get_learners() {
        incoming.push(crate::ports::raftrs::shims::raft_proto::new_conf_change_single(
            *id,
            ConfChangeType::AddLearnerNode,
        ));
    }
    // Same for LearnersNext; these are nodes we want to be learners but which
    // are currently voters in the outgoing config.
    for id in cs.get_learners_next() {
        incoming.push(crate::ports::raftrs::shims::raft_proto::new_conf_change_single(
            *id,
            ConfChangeType::AddLearnerNode,
        ));
    }
    (outgoing, incoming)
}

/// Restore takes a Changer (which must represent an empty configuration), and runs a
/// sequence of changes enacting the configuration described in the ConfState.
///
/// TODO(jay) find a way to only take `ProgressMap` instead of a whole tracker.
pub fn restore(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> Result<()> {
    let (outgoing, incoming) = to_conf_change_single(cs);
    if outgoing.is_empty() {
        for i in incoming {
            let (cfg, changes) = Changer::new(tracker).simple(&[i])?;
            tracker.apply_conf(cfg, changes, next_idx);
        }
    } else {
        for cc in outgoing {
            let (cfg, changes) = Changer::new(tracker).simple(&[cc])?;
            tracker.apply_conf(cfg, changes, next_idx);
        }
        let (cfg, changes) = Changer::new(tracker).enter_joint(cs.auto_leave, &incoming)?;
        tracker.apply_conf(cfg, changes, next_idx);
    }
    Ok(())
}

verus! {

/// [A10] `restore` for the verified region (a gated wrapper, as the Changer's;
/// the body above stays trusted). The contract: from an empty tracker, the
/// configuration the `ConfState` describes, with a fresh progress for every
/// node of it -- what the Changer's `simple` / `enter_joint` steps leave for
/// a well-shaped `ConfState` (`cs_shape_ok`), which they never refuse.
#[verifier::external_body]
// [port, T3] the gated wrapper (as `simple_gated`): the body above stays raft-rs's
pub fn restore_gated(tracker: &mut ProgressTracker, next_idx: u64, cs: &ConfState) -> (r: Result<()>)
    requires
        old(tracker).wf(), next_idx >= 1,
        old(tracker).progress@ == Map::<u64, Progress>::empty(),
        old(tracker).conf.voters.incoming_view() == Set::<u64>::empty(),
        old(tracker).conf.voters.outgoing_view() == Set::<u64>::empty(),
        old(tracker).conf.learners@ == Set::<u64>::empty(),
        old(tracker).conf.learners_next@ == Set::<u64>::empty(),
        crate::ports::raftrs::coupling::cs_shape_ok(*cs),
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
    restore(tracker, next_idx, cs) // [port, T3] the wrapper's one call
}

} // verus!
