//! Port of raft-rs `src/tracker/progress.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

use crate::ports::raftrs::{Inflights, ProgressState, INVALID_INDEX};
use crate::ports::raftrs::shims::cmp;
use vstd::prelude::*;

verus! {

/// The progress of catching up from a restart.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Progress {
    /// How much state is matched.
    pub matched: u64,
    /// The next index to apply
    pub next_idx: u64,
    /// When in ProgressStateProbe, leader sends at most one replication message
    /// per heartbeat interval. It also probes actual progress of the follower.
    ///
    /// When in ProgressStateReplicate, leader optimistically increases next
    /// to the latest entry sent after sending replication message. This is
    /// an optimized state for fast replicating log entries to the follower.
    ///
    /// When in ProgressStateSnapshot, leader should have sent out snapshot
    /// before and stop sending any replication message.
    pub state: ProgressState,
    /// Paused is used in ProgressStateProbe.
    /// When Paused is true, raft should pause sending replication message to this peer.
    pub paused: bool,
    /// This field is used in ProgressStateSnapshot.
    /// If there is a pending snapshot, the pendingSnapshot will be set to the
    /// index of the snapshot. If pendingSnapshot is set, the replication process of
    /// this Progress will be paused. raft will not resend snapshot until the pending one
    /// is reported to be failed.
    pub pending_snapshot: u64,
    /// This field is used in request snapshot.
    /// If there is a pending request snapshot, this will be set to the request
    /// index of the snapshot.
    pub pending_request_snapshot: u64,

    /// This is true if the progress is recently active. Receiving any messages
    /// from the corresponding follower indicates the progress is active.
    /// RecentActive can be reset to false after an election timeout.
    pub recent_active: bool,

    /// Inflights is a sliding window for the inflight messages.
    /// When inflights is full, no more message should be sent.
    /// When a leader sends out a message, the index of the last
    /// entry should be added to inflights. The index MUST be added
    /// into inflights in order.
    /// When a leader receives a reply, the previous inflights should
    /// be freed by calling inflights.freeTo.
    pub ins: Inflights,

    /// Only logs replicated to different group will be committed if any group is configured.
    pub commit_group_id: u64,

    /// Committed index in raft_log
    pub committed_index: u64,
}

impl Progress {
    /// [port, A2] Well-formedness: the inflight window is well-formed and
    /// the log positions leave room for the `+ 1` steps raft-rs takes on
    /// them (raft-rs never checks; indices are far below 2^64 in practice,
    /// so the bound surfaces as an input contract at the API).
    pub open spec fn wf(&self) -> bool {
        &&& self.ins.wf()
        &&& self.matched < u64::MAX
        &&& self.pending_snapshot < u64::MAX
        &&& self.next_idx >= 1
    }

    /// Creates a new progress with the given settings.
    pub fn new(next_idx: u64, ins_size: usize) -> (out: Self)
        requires ins_size <= usize::MAX / 2, next_idx >= 1,
        ensures out.wf(),
            // [A9] what a fresh progress holds (a node newly added to the configuration)
            out.matched == 0, out.next_idx == next_idx, out.state == ProgressState::Probe, !out.paused,
            out.pending_snapshot == 0, out.pending_request_snapshot == 0, !out.recent_active,
    {
        Progress {
            matched: 0,
            next_idx,
            state: ProgressState::default(),
            paused: false,
            pending_snapshot: 0,
            pending_request_snapshot: 0,
            recent_active: false,
            ins: Inflights::new(ins_size),
            commit_group_id: 0,
            committed_index: 0,
        }
    }

    fn reset_state(&mut self, state: ProgressState)
        requires old(self).wf(),
        ensures self.wf(), self.matched == old(self).matched, self.next_idx == old(self).next_idx,
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.state == state, self.pending_snapshot == 0, self.paused == false,
    {
        self.paused = false;
        self.pending_snapshot = 0;
        self.state = state;
        self.ins.reset();
    }

    pub(crate) fn reset(&mut self, next_idx: u64)
        requires old(self).wf(), next_idx >= 1,
        ensures self.wf(), self.matched == 0, self.next_idx == next_idx, self.pending_request_snapshot == INVALID_INDEX,
            self.pending_snapshot == 0, self.state == ProgressState::Probe,
    {
        self.matched = 0;
        self.next_idx = next_idx;
        self.state = ProgressState::default();
        self.paused = false;
        self.pending_snapshot = 0;
        self.pending_request_snapshot = INVALID_INDEX;
        self.recent_active = false;
        self.ins.reset();
    }

    /// Changes the progress to a probe.
    pub fn become_probe(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.matched == old(self).matched,
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.state == ProgressState::Probe, self.pending_snapshot == 0,
            old(self).state != ProgressState::Snapshot ==> self.next_idx == old(self).matched + 1,
            // [A10] after a snapshot: probing from the snapshot's end at least
            old(self).state == ProgressState::Snapshot ==>
                self.next_idx == (if old(self).matched + 1 >= old(self).pending_snapshot + 1 { old(self).matched + 1 } else { old(self).pending_snapshot + 1 }),
    {
        // If the original state is ProgressStateSnapshot, progress knows that
        // the pending snapshot has been sent to this peer successfully, then
        // probes from pendingSnapshot + 1.
        if self.state == ProgressState::Snapshot {
            let pending_snapshot = self.pending_snapshot;
            self.reset_state(ProgressState::Probe);
            self.next_idx = cmp::max(self.matched + 1, pending_snapshot + 1);
        } else {
            self.reset_state(ProgressState::Probe);
            self.next_idx = self.matched + 1;
        }
    }

    /// Changes the progress to a Replicate.
    #[inline]
    pub fn become_replicate(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.matched == old(self).matched, self.next_idx == old(self).matched + 1,
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.state == ProgressState::Replicate, self.pending_snapshot == 0,
    {
        self.reset_state(ProgressState::Replicate);
        self.next_idx = self.matched + 1;
    }

    /// Changes the progress to a snapshot.
    #[inline]
    pub fn become_snapshot(&mut self, snapshot_idx: u64)
        requires old(self).wf(), snapshot_idx < u64::MAX,
        ensures self.wf(), self.matched == old(self).matched, self.next_idx == old(self).next_idx,
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.state == ProgressState::Snapshot, self.pending_snapshot == snapshot_idx, // [A10]
    {
        self.reset_state(ProgressState::Snapshot);
        self.pending_snapshot = snapshot_idx;
    }

    /// Sets the snapshot to failure.
    #[inline]
    pub fn snapshot_failure(&mut self)
        ensures *self == (Progress { pending_snapshot: 0, ..*old(self) }),
    {
        self.pending_snapshot = 0;
    }

    /// Returns true if Match is equal or higher than the pendingSnapshot.
    #[inline]
    pub fn is_snapshot_caught_up(&self) -> (r: bool)
        ensures r == (self.state == ProgressState::Snapshot && self.matched >= self.pending_snapshot), // [A10]
    {
        self.state == ProgressState::Snapshot && self.matched >= self.pending_snapshot
    }

    /// Returns false if the given n index comes from an outdated message.
    /// Otherwise it updates the progress and returns true.
    pub fn maybe_update(&mut self, n: u64) -> (r: bool)
        requires old(self).wf(), n < u64::MAX,
        ensures self.wf(),
            r == (old(self).matched < n),
            self.matched == (if r { n } else { old(self).matched }),
            self.next_idx == (if old(self).next_idx < n + 1 { (n + 1) as u64 } else { old(self).next_idx }),
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.pending_snapshot == old(self).pending_snapshot,
            self.state == old(self).state,
    {
        let need_update = self.matched < n;
        if need_update {
            self.matched = n;
            self.resume();
        };

        if self.next_idx < n + 1 {
            self.next_idx = n + 1
        }

        need_update
    }

    /// update committed_index.
    pub fn update_committed(&mut self, committed_index: u64)
        ensures *self == (Progress { committed_index: if committed_index > old(self).committed_index { committed_index } else { old(self).committed_index }, ..*old(self) }),
    {
        if committed_index > self.committed_index {
            self.committed_index = committed_index
        }
    }

    /// Optimistically advance the index
    #[inline]
    pub fn optimistic_update(&mut self, n: u64)
        requires n < u64::MAX,
        ensures *self == (Progress { next_idx: (n + 1) as u64, ..*old(self) }),
    {
        self.next_idx = n + 1;
    }

    /// Returns false if the given index comes from an out of order message.
    /// Otherwise it decreases the progress next index to min(rejected, last)
    /// and returns true.
    pub fn maybe_decr_to(&mut self, rejected: u64, match_hint: u64, request_snapshot: u64) -> (r: bool)
        requires old(self).wf(), match_hint < u64::MAX,
        ensures self.wf(),
            self.matched == old(self).matched,
            self.state == old(self).state,
            self.pending_snapshot == old(self).pending_snapshot,
            request_snapshot == INVALID_INDEX ==> self.pending_request_snapshot == old(self).pending_request_snapshot,
            !r ==> self.next_idx == old(self).next_idx,
            // [port, A3] the backtrack never leaves [matched + 1, old next]: a
            // replicating follower restarts right after its match, a probing
            // one steps below the rejected position
            (r && request_snapshot == INVALID_INDEX) ==>
                self.next_idx >= old(self).matched + 1
                && (self.next_idx == old(self).matched + 1 || self.next_idx < old(self).next_idx),
    {
        if self.state == ProgressState::Replicate {
            // the rejection must be stale if the progress has matched and "rejected"
            // is smaller than "match".
            // Or rejected equals to matched and request_snapshot is the INVALID_INDEX.
            if rejected < self.matched
                || (rejected == self.matched && request_snapshot == INVALID_INDEX)
            {
                return false;
            }
            if request_snapshot == INVALID_INDEX {
                self.next_idx = self.matched + 1;
            } else {
                self.pending_request_snapshot = request_snapshot;
            }
            return true;
        }

        // The rejection must be stale if "rejected" does not match next - 1.
        // Do not consider it stale if it is a request snapshot message.
        if (self.next_idx == 0 || self.next_idx - 1 != rejected)
            && request_snapshot == INVALID_INDEX
        {
            return false;
        }

        // Do not decrease next index if it's requesting snapshot.
        if request_snapshot == INVALID_INDEX {
            self.next_idx = cmp::min(rejected, match_hint + 1);
            if self.next_idx < self.matched + 1 {
                self.next_idx = self.matched + 1;
            }
        } else if self.pending_request_snapshot == INVALID_INDEX {
            // Allow requesting snapshot even if it's not Replicate.
            self.pending_request_snapshot = request_snapshot;
        }
        self.resume();
        true
    }

    /// Determine whether progress is paused.
    #[inline]
    pub fn is_paused(&self) -> (r: bool)
        // [0b-0] what the senders rely on: an unpaused progress is never in Snapshot
        // state and, when replicating, has room in its window (`update_state`'s contract)
        ensures r == (match self.state {
            ProgressState::Probe => self.paused,
            ProgressState::Replicate => self.ins.spec_full(),
            ProgressState::Snapshot => true,
        }),
    {
        match self.state {
            ProgressState::Probe => self.paused,
            ProgressState::Replicate => self.ins.full(),
            ProgressState::Snapshot => true,
        }
    }

    /// Resume progress
    #[inline]
    pub fn resume(&mut self)
        ensures *self == (Progress { paused: false, ..*old(self) }),
    {
        self.paused = false;
    }

    /// Pause progress.
    #[inline]
    pub fn pause(&mut self)
        ensures *self == (Progress { paused: true, ..*old(self) }),
    {
        self.paused = true;
    }

    /// Update inflight msgs and next_idx
    pub fn update_state(&mut self, last: u64)
        requires old(self).wf(), last < u64::MAX,
            // [0b-0] raft-rs: never called in Snapshot state (gate) nor on a full replicate window
            old(self).state != ProgressState::Snapshot,
            old(self).state == ProgressState::Replicate ==> !old(self).ins.spec_full(),
        ensures self.wf(), self.matched == old(self).matched,
            self.pending_request_snapshot == old(self).pending_request_snapshot,
            self.pending_snapshot == old(self).pending_snapshot, self.state == old(self).state,
            self.next_idx == old(self).next_idx || self.next_idx == last + 1,
    {
        match self.state {
            ProgressState::Replicate => {
                self.optimistic_update(last);
                self.ins.add(last);
            }
            ProgressState::Probe => self.pause(),
            ProgressState::Snapshot => panic!(
                "updating progress state in unhandled state {:?}",
                self.state
            ),
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn new_progress(
        state: ProgressState,
        matched: u64,
        next_idx: u64,
        pending_snapshot: u64,
        ins_size: usize,
    ) -> Progress {
        let mut p = Progress::new(next_idx, ins_size);
        p.state = state;
        p.matched = matched;
        p.pending_snapshot = pending_snapshot;
        p
    }

    #[test]
    fn test_progress_is_paused() {
        let tests = [
            (ProgressState::Probe, false, false),
            (ProgressState::Probe, true, true),
            (ProgressState::Replicate, false, false),
            (ProgressState::Replicate, true, false),
            (ProgressState::Snapshot, false, true),
            (ProgressState::Snapshot, true, true),
        ];
        for (i, &(state, paused, w)) in tests.iter().enumerate() {
            let mut p = new_progress(state, 0, 0, 0, 256);
            p.paused = paused;
            if p.is_paused() != w {
                panic!("#{}: shouldwait = {}, want {}", i, p.is_paused(), w)
            }
        }
    }

    // test_progress_resume ensures that progress.maybeUpdate and progress.maybeDecrTo
    // will reset progress.paused.
    #[test]
    fn test_progress_resume() {
        let mut p = Progress::new(2, 256);
        p.paused = true;
        p.maybe_decr_to(1, 1, INVALID_INDEX);
        assert!(!p.paused, "paused= true, want false");
        p.paused = true;
        p.maybe_update(2);
        assert!(!p.paused, "paused= true, want false");
    }

    #[test]
    fn test_progress_become_probe() {
        let matched = 1u64;
        let mut tests = [
            (
                new_progress(ProgressState::Replicate, matched, 5, 0, 256),
                2,
            ),
            // snapshot finish
            (
                new_progress(ProgressState::Snapshot, matched, 5, 10, 256),
                11,
            ),
            // snapshot failure
            (new_progress(ProgressState::Snapshot, matched, 5, 0, 256), 2),
        ];
        for (i, &mut (ref mut p, wnext)) in tests.iter_mut().enumerate() {
            p.become_probe();
            if p.state != ProgressState::Probe {
                panic!(
                    "#{}: state = {:?}, want {:?}",
                    i,
                    p.state,
                    ProgressState::Probe
                );
            }
            if p.matched != matched {
                panic!("#{}: match = {:?}, want {:?}", i, p.matched, matched);
            }
            if p.next_idx != wnext {
                panic!("#{}: next = {}, want {}", i, p.next_idx, wnext);
            }
        }
    }

    #[test]
    fn test_progress_become_replicate() {
        let mut p = new_progress(ProgressState::Probe, 1, 5, 0, 256);
        p.become_replicate();

        assert_eq!(p.state, ProgressState::Replicate);
        assert_eq!(p.matched, 1);
        assert_eq!(p.matched + 1, p.next_idx);
    }

    #[test]
    fn test_progress_become_snapshot() {
        let mut p = new_progress(ProgressState::Probe, 1, 5, 0, 256);
        p.become_snapshot(10);
        assert_eq!(p.state, ProgressState::Snapshot);
        assert_eq!(p.matched, 1);
        assert_eq!(p.pending_snapshot, 10);
    }

    #[test]
    fn test_progress_update() {
        let (prev_m, prev_n) = (3u64, 5u64);
        let tests = [
            (prev_m - 1, prev_m, prev_n, false),
            (prev_m, prev_m, prev_n, false),
            (prev_m + 1, prev_m + 1, prev_n, true),
            (prev_m + 2, prev_m + 2, prev_n + 1, true),
        ];
        for (i, &(update, wm, wn, wok)) in tests.iter().enumerate() {
            let mut p = Progress::new(prev_n, 256);
            p.matched = prev_m;
            let ok = p.maybe_update(update);
            if ok != wok {
                panic!("#{i}: ok= {ok}, want {wok}");
            }
            if p.matched != wm {
                panic!("#{}: match= {}, want {}", i, p.matched, wm);
            }
            if p.next_idx != wn {
                panic!("#{}: next= {}, want {}", i, p.next_idx, wn);
            }
        }
    }

    #[test]
    fn test_progress_maybe_decr() {
        let tests = vec![
            // state replicate and rejected is not greater than match
            (ProgressState::Replicate, 5, 10, 5, 5, false, 10),
            // state replicate and rejected is not greater than match
            (ProgressState::Replicate, 5, 10, 4, 4, false, 10),
            // state replicate and rejected is greater than match
            // directly decrease to match+1
            (ProgressState::Replicate, 5, 10, 9, 9, true, 6),
            // next-1 != rejected is always false
            (ProgressState::Probe, 0, 0, 0, 0, false, 0),
            // next-1 != rejected is always false
            (ProgressState::Probe, 0, 10, 5, 5, false, 10),
            // next>1 = decremented by 1
            (ProgressState::Probe, 0, 10, 9, 9, true, 9),
            // next>1 = decremented by 1
            (ProgressState::Probe, 0, 2, 1, 1, true, 1),
            // next<=1 = reset to 1
            (ProgressState::Probe, 0, 1, 0, 0, true, 1),
            // decrease to min(rejected, last+1)
            (ProgressState::Probe, 0, 10, 9, 2, true, 3),
            // rejected < 1, reset to 1
            (ProgressState::Probe, 0, 10, 9, 0, true, 1),
        ];
        for (i, &(state, m, n, rejected, last, w, wn)) in tests.iter().enumerate() {
            let mut p = new_progress(state, m, n, 0, 0);
            if p.maybe_decr_to(rejected, last, 0) != w {
                panic!("#{}: maybeDecrTo= {}, want {}", i, !w, w);
            }
            if p.matched != m {
                panic!("#{}: match= {}, want {}", i, p.matched, m);
            }
            if p.next_idx != wn {
                panic!("#{}: next= {}, want {}", i, p.next_idx, wn);
            }
        }
    }
}
