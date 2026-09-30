//! Port of raft-rs `src/confchange/changer.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

use crate::ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType};
use crate::ports::raftrs::tracker::{Configuration, ProgressMap, ProgressTracker, last_map_change};
use crate::ports::raftrs::alpha::{gated_singles, adds_of, removes_of, learners_of, last_change, removed_in};
use crate::ports::raftrs::{Error, Result};

use vstd::prelude::*;

verus! {

// [A9] The change log's types are visible to the verified region: the
// tracker's `apply_conf` consumes them there.
/// Change log for progress map.
#[derive(Clone, Copy, PartialEq, Eq, Structural)] // [port, T9] compared by the verified `apply_conf`
pub enum MapChangeType {
    Add,
    Remove,
}

/// Changes made by `Changer`.
pub type MapChange = Vec<(u64, MapChangeType)>;

/// [A9] `Changer::new(prs).simple(ccs)` for one gated change, as the verified
/// region sees it (ledger: trusted contract on the change arithmetic). Under the
/// gate's shape (`conf_shape_ok`) it is accepted exactly in a stable configuration
/// and not down to no voters ([A9-2]: a simple change in a joint configuration, or
/// of the last voter, is raft-rs's error, read as the spec's no-op apply).
/// Accepted, an AddNode makes the node a voter (with a fresh progress when it was
/// not tracked, out of the learners when it was one), a RemoveNode drops it from
/// the voters and the learners (and its progress), an AddLearnerNode of a node that
/// is not yet a learner makes it one (out of the voters; a fresh progress when it
/// was not tracked) and of a learner changes nothing.
// [port, T3] the `Changer` methods reached through free functions (a `Changer` borrows the tracker across the match)
#[verifier::external_body]
pub fn simple_gated(prs: &ProgressTracker, ccs: &[ConfChangeSingle]) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires
        prs.conf_shape_ok(),
        ccs@.len() == 1,
        ccs@[0].node_id != 0,
    ensures
        r is Ok <==> (prs.conf.voters.outgoing_view() == Set::<u64>::empty()
            && (ccs@[0].change_type != ConfChangeType::AddNode ==>
                prs.conf.voters.incoming_view().remove(ccs@[0].node_id) != Set::<u64>::empty())),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let id = ccs@[0].node_id;
            let v = prs.conf.voters.incoming_view();
            let l = prs.conf.learners@;
            let tr = prs.progress@.dom();
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& (ccs@[0].change_type == ConfChangeType::AddNode ==>
                    cfg.voters.incoming_view() == v.insert(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] }))
            &&& (ccs@[0].change_type == ConfChangeType::RemoveNode ==>
                    cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { seq![(id, MapChangeType::Remove)] } else { Seq::<(u64, MapChangeType)>::empty() }))
            &&& (ccs@[0].change_type == ConfChangeType::AddLearnerNode ==>
                    (l.contains(id) ==> cfg.voters.incoming_view() == v && cfg.learners@ == l && changes@ == Seq::<(u64, MapChangeType)>::empty())
                    && (!l.contains(id) ==> cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.insert(id)
                        && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] })))
        }),
{
    // [port, T3] the raft-rs call
    Changer::new(prs).simple(ccs)
}

/// [A9-2] `Changer::new(prs).leave_joint()` as the verified region sees it
/// (ledger: trusted contract on the change arithmetic). Under the gate's shape it
/// is accepted exactly in a joint configuration; it keeps the incoming half, drops
/// the outgoing one and `auto_leave`, makes the staged learners learners, and its
/// change log removes the progress of every node of the outgoing half that is
/// neither in the incoming one nor a learner now (an id at most once), and nothing
/// else.
// [port, T3] (as above)
#[verifier::external_body]
pub fn leave_joint_gated(prs: &ProgressTracker) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires prs.conf_shape_ok(),
    ensures
        r is Ok <==> prs.conf.voters.outgoing_view() != Set::<u64>::empty(),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let inc = prs.conf.voters.incoming_view();
            let out = prs.conf.voters.outgoing_view();
            let l1 = prs.conf.learners@.union(prs.conf.learners_next@);
            &&& cfg.voters.incoming_view() == inc
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners@ == l1
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& forall|k: int| 0 <= k < changes@.len() ==> (#[trigger] changes@[k]).1 == MapChangeType::Remove
                    && out.contains(changes@[k].0) && !inc.contains(changes@[k].0) && !l1.contains(changes@[k].0)
            &&& forall|id: u64| #[trigger] out.contains(id) && !inc.contains(id) && !l1.contains(id) ==>
                    last_map_change(changes@, id) == Some(MapChangeType::Remove)
        }),
{
    // [port, T3] the raft-rs call
    Changer::new(prs).leave_joint()
}

/// [A9-2] `Changer::new(prs).enter_joint(auto_leave, ccs)` as the verified
/// region sees it (ledger: trusted contract on the change arithmetic), for a batch
/// of changes of non-zero nodes. Under the gate's shape it is accepted exactly in a
/// stable configuration that stays non-empty. The old voters become the outgoing
/// half; the incoming half is the old voters less the removed and demoted nodes
/// plus the added ones (a node's last change decides: `apply` runs the singles in
/// order); the learners are the old ones, less those made voters or removed, plus
/// the nodes demoted or added as learners that are not old voters; an old voter
/// demoted is staged (`learners_next`) until the leave; `auto_leave` is as asked.
/// Its change log: a node outside the old voters ends with a fresh progress (Add)
/// exactly when its last change adds it (as a voter or a learner) and it had no
/// progress or the batch removes it first ([A13 F1] the singles run in order, so an
/// old learner removed and then re-added gets a fresh progress: `Remove(id), Add(id)`);
/// a Remove is only of a node outside the old voters whose last change removes it,
/// and every old learner so removed gets one; an old voter's progress is never
/// touched (it is in the outgoing half).
// [port, T3] (as above)
#[verifier::external_body]
pub fn enter_joint_gated(prs: &ProgressTracker, auto_leave: bool, ccs: &[ConfChangeSingle]) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires
        prs.conf_shape_ok(),
        gated_singles(ccs@),
    ensures
        r is Ok <==> (prs.conf.voters.outgoing_view() == Set::<u64>::empty()
            && prs.conf.voters.incoming_view() != Set::<u64>::empty()
            && prs.conf.voters.incoming_view().difference(removes_of(ccs@)).union(adds_of(ccs@)) != Set::<u64>::empty()),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let v = prs.conf.voters.incoming_view();
            let l = prs.conf.learners@;
            let tr = prs.progress@.dom();
            let cs = ccs@;
            &&& cfg.voters.incoming_view() == v.difference(removes_of(cs)).union(adds_of(cs))
            &&& cfg.voters.outgoing_view() == v
            &&& cfg.learners@ == l.filter(|id: u64| last_change(cs, id) != Some(ConfChangeType::AddNode)
                        && last_change(cs, id) != Some(ConfChangeType::RemoveNode))
                    .union(learners_of(cs).difference(v))
            &&& cfg.learners_next@ == learners_of(cs).intersect(v)
            &&& cfg.auto_leave == auto_leave
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Add)
                    <==> (!v.contains(id)
                        && (!tr.contains(id) || removed_in(cs, id))
                        && (last_change(cs, id) == Some(ConfChangeType::AddNode) || last_change(cs, id) == Some(ConfChangeType::AddLearnerNode)))
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Remove)
                    ==> !v.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
            &&& forall|id: u64| #[trigger] l.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
                    ==> last_map_change(changes@, id) == Some(MapChangeType::Remove)
            &&& forall|id: u64| #[trigger] v.contains(id) ==> last_map_change(changes@, id) is None
        }),
{
    // [port, T3] the raft-rs call
    Changer::new(prs).enter_joint(auto_leave, ccs)
}

} // verus!

/// A map that stores updates instead of apply them directly.
pub struct IncrChangeMap<'a> {
    changes: MapChange,
    base: &'a ProgressMap,
}

impl IncrChangeMap<'_> {
    pub fn into_changes(self) -> MapChange {
        self.changes
    }

    fn contains(&self, id: u64) -> bool {
        match self.changes.iter().rfind(|(i, _)| *i == id) {
            Some((_, MapChangeType::Remove)) => false,
            Some((_, MapChangeType::Add)) => true,
            None => self.base.contains_key(&id),
        }
    }
}

/// Changer facilitates configuration changes.
///
/// It exposes methods to handle
/// simple and joint consensus while performing the proper validation that allows
/// refusing invalid configuration changes before they affect the active
/// configuration.
pub struct Changer<'a> {
    tracker: &'a ProgressTracker,
}

impl Changer<'_> {
    /// Creates a changer.
    pub fn new(tracker: &ProgressTracker) -> Changer<'_> {
        Changer { tracker }
    }

    /// Verifies that the outgoing (=right) majority config of the joint
    /// config is empty and initializes it with a copy of the incoming (=left)
    /// majority config. That is, it transitions from
    /// ```text
    ///     (1 2 3)&&()
    /// ```
    /// to
    /// ```text
    ///     (1 2 3)&&(1 2 3)
    /// ```.
    ///
    /// The supplied changes are then applied to the incoming majority config,
    /// resulting in a joint configuration that in terms of the Raft thesis[1]
    /// (Section 4.3) corresponds to `C_{new,old}`.
    ///
    /// [1]: https://github.com/ongardie/dissertation/blob/master/online-trim.pdf
    pub fn enter_joint(
        &self,
        auto_leave: bool,
        ccs: &[ConfChangeSingle],
    ) -> Result<(Configuration, MapChange)> {
        if super::joint(self.tracker.conf()) {
            return Err(Error::ConfChangeError("config is already joint".to_owned()));
        }
        let (mut cfg, mut prs) = self.check_and_copy()?;
        if cfg.voters().incoming.is_empty() {
            // We allow adding nodes to an empty config for convenience (testing and
            // bootstrap), but you can't enter a joint state.
            return Err(Error::ConfChangeError(
                "can't make a zero-voter config joint".to_owned(),
            ));
        }
        cfg.voters
            .outgoing
            .extend(cfg.voters.incoming.iter().cloned());
        self.apply(&mut cfg, &mut prs, ccs)?;
        cfg.auto_leave = auto_leave;
        check_invariants(&cfg, &prs)?;
        Ok((cfg, prs.into_changes()))
    }

    /// Transitions out of a joint configuration. It is an error to call this method if
    /// the configuration is not joint, i.e. if the outgoing majority config is empty.
    ///
    /// The outgoing majority config of the joint configuration will be removed, that is,
    /// the incoming config is promoted as the sole decision maker. In the notation of
    /// the Raft thesis[1] (Section 4.3), this method transitions from `C_{new,old}` into
    /// `C_new`.
    ///
    /// At the same time, any staged learners (LearnersNext) the addition of which was
    /// held back by an overlapping voter in the former outgoing config will be inserted
    /// into Learners.
    ///
    /// [1]: https://github.com/ongardie/dissertation/blob/master/online-trim.pdf
    pub fn leave_joint(&self) -> Result<(Configuration, MapChange)> {
        if !super::joint(self.tracker.conf()) {
            return Err(Error::ConfChangeError(
                "can't leave a non-joint config".to_owned(),
            ));
        }
        let (mut cfg, mut prs) = self.check_and_copy()?;
        if cfg.voters().outgoing.is_empty() {
            return Err(Error::ConfChangeError(format!(
                "configuration is not joint: {cfg:?}"
            )));
        }
        cfg.learners.extend(cfg.learners_next.drain());

        for id in &*cfg.voters.outgoing {
            if !cfg.voters.incoming.contains(id) && !cfg.learners.contains(id) {
                prs.changes.push((*id, MapChangeType::Remove));
            }
        }

        cfg.voters.outgoing.clear();
        cfg.auto_leave = false;
        check_invariants(&cfg, &prs)?;
        Ok((cfg, prs.into_changes()))
    }

    /// Carries out a series of configuration changes that (in aggregate) mutates the
    /// incoming majority config `Voters[0]` by at most one. This method will return an
    /// error if that is not the case, if the resulting quorum is zero, or if the
    /// configuration is in a joint state (i.e. if there is an outgoing configuration).
    pub fn simple(&mut self, ccs: &[ConfChangeSingle]) -> Result<(Configuration, MapChange)> {
        if super::joint(self.tracker.conf()) {
            return Err(Error::ConfChangeError(
                "can't apply simple config change in joint config".to_owned(),
            ));
        }
        let (mut cfg, mut prs) = self.check_and_copy()?;
        self.apply(&mut cfg, &mut prs, ccs)?;

        if cfg
            .voters
            .incoming
            .symmetric_difference(&self.tracker.conf().voters.incoming)
            .count()
            > 1
        {
            return Err(Error::ConfChangeError(
                "more than one voter changed without entering joint config".to_owned(),
            ));
        }
        check_invariants(&cfg, &prs)?;
        Ok((cfg, prs.into_changes()))
    }

    /// Applies a change to the configuration. By convention, changes to voters are always
    /// made to the incoming majority config. Outgoing is either empty or preserves the
    /// outgoing majority configuration while in a joint state.
    fn apply(
        &self,
        cfg: &mut Configuration,
        prs: &mut IncrChangeMap,
        ccs: &[ConfChangeSingle],
    ) -> Result<()> {
        for cc in ccs {
            if cc.node_id == 0 {
                // Replaces the NodeID with zero if it decides (downstream of
                // raft) to not apply a change, so we have to have explicit code
                // here to ignore these.
                continue;
            }
            match cc.get_change_type() {
                ConfChangeType::AddNode => self.make_voter(cfg, prs, cc.node_id),
                ConfChangeType::AddLearnerNode => self.make_learner(cfg, prs, cc.node_id),
                ConfChangeType::RemoveNode => self.remove(cfg, prs, cc.node_id),
            }
        }
        if cfg.voters().incoming.is_empty() {
            return Err(Error::ConfChangeError("removed all voters".to_owned()));
        }
        Ok(())
    }

    /// Adds or promotes the given ID to be a voter in the incoming majority config.
    fn make_voter(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64) {
        if !prs.contains(id) {
            self.init_progress(cfg, prs, id, false);
            return;
        }

        cfg.voters.incoming.insert(id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);
    }

    /// Makes the given ID a learner or stages it to be a learner once an active joint
    /// configuration is exited.
    ///
    /// The former happens when the peer is not a part of the outgoing config, in which
    /// case we either add a new learner or demote a voter in the incoming config.
    ///
    /// The latter case occurs when the configuration is joint and the peer is a voter
    /// in the outgoing config. In that case, we do not want to add the peer as a learner
    /// because then we'd have to track a peer as a voter and learner simultaneously.
    /// Instead, we add the learner to LearnersNext, so that it will be added to Learners
    /// the moment the outgoing config is removed by LeaveJoint().
    fn make_learner(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64) {
        if !prs.contains(id) {
            self.init_progress(cfg, prs, id, true);
            return;
        }

        if cfg.learners.contains(&id) {
            return;
        }

        cfg.voters.incoming.remove(&id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);

        // Use LearnersNext if we can't add the learner to Learners directly, i.e.
        // if the peer is still tracked as a voter in the outgoing config. It will
        // be turned into a learner in LeaveJoint().
        //
        // Otherwise, add a regular learner right away.
        if cfg.voters().outgoing.contains(&id) {
            cfg.learners_next.insert(id);
        } else {
            cfg.learners.insert(id);
        }
    }

    /// Removes this peer as a voter or learner from the incoming config.
    fn remove(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64) {
        if !prs.contains(id) {
            return;
        }

        cfg.voters.incoming.remove(&id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);

        // If the peer is still a voter in the outgoing config, keep the Progress.
        if !cfg.voters.outgoing.contains(&id) {
            prs.changes.push((id, MapChangeType::Remove));
        }
    }

    /// Initializes a new progress for the given node or learner.
    fn init_progress(
        &self,
        cfg: &mut Configuration,
        prs: &mut IncrChangeMap,
        id: u64,
        is_learner: bool,
    ) {
        if !is_learner {
            cfg.voters.incoming.insert(id);
        } else {
            cfg.learners.insert(id);
        }
        prs.changes.push((id, MapChangeType::Add));
    }

    /// Copies the tracker's config. It returns an error if checkInvariants does.
    ///
    /// Unlike Etcd, we don't copy progress as we don't need to mutate the `is_learner`
    /// flags. Additions and Removals should be done after everything is checked OK.
    fn check_and_copy(&self) -> Result<(Configuration, IncrChangeMap<'_>)> {
        let prs = IncrChangeMap {
            changes: vec![],
            base: self.tracker.progress(),
        };
        check_invariants(self.tracker.conf(), &prs)?;
        Ok((self.tracker.conf().clone(), prs))
    }
}

/// Makes sure that the config and progress are compatible with each other.
/// This is used to check both what the Changer is initialized with, as well
/// as what it returns.
fn check_invariants(cfg: &Configuration, prs: &IncrChangeMap) -> Result<()> {
    // NB: intentionally allow the empty config. In production we'll never see a
    // non-empty config (we prevent it from being created) but we will need to
    // be able to *create* an initial config, for example during bootstrap (or
    // during tests). Instead of having to hand-code this, we allow
    // transitioning from an empty config into any other legal and non-empty
    // config.
    for id in cfg.voters().ids().iter() {
        if !prs.contains(id) {
            return Err(Error::ConfChangeError(format!(
                "no progress for voter {id}"
            )));
        }
    }
    for id in &cfg.learners {
        if !prs.contains(*id) {
            return Err(Error::ConfChangeError(format!(
                "no progress for learner {id}"
            )));
        }
        // Conversely Learners and Voters doesn't intersect at all.
        if cfg.voters().outgoing.contains(id) {
            return Err(Error::ConfChangeError(format!(
                "{id} is in learners and outgoing voters"
            )));
        }
        if cfg.voters().incoming.contains(id) {
            return Err(Error::ConfChangeError(format!(
                "{id} is in learners and incoming voters"
            )));
        }
    }
    for id in &cfg.learners_next {
        if !prs.contains(*id) {
            return Err(Error::ConfChangeError(format!(
                "no progress for learner(next) {id}"
            )));
        }

        // Any staged learner was staged because it could not be directly added due
        // to a conflicting voter in the outgoing config.
        if !cfg.voters().outgoing.contains(id) {
            return Err(Error::ConfChangeError(format!(
                "{id} is in learners_next and outgoing voters"
            )));
        }
    }

    if !super::joint(cfg) {
        // Etcd enforces outgoing and learner_next to be nil map. But there is no nil
        // in rust. We just check empty for simplicity.
        if !cfg.learners_next().is_empty() {
            return Err(Error::ConfChangeError(
                "learners_next must be empty when not joint".to_owned(),
            ));
        }
        if cfg.auto_leave {
            return Err(Error::ConfChangeError(
                "auto_leave must be false when not joint".to_owned(),
            ));
        }
    }

    Ok(())
}
