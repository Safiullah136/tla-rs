//! [O4-8] The request builder of openraft `replication/stream_state.rs` (pinned: third_party/openraft.lock),
//! lifted into a port-own carrier (as `core/protocol.rs`, TO1). `StreamState::next_request` reads the published
//! submitted id, the entries, the published accepted io and the published commit, each at an `await` or a channel
//! borrow, so the core may run between any two reads; it is extracted verbatim by scripts/port_seed_openraft.py
//! (`LIFTS` in scripts/port_openraft_expansions.py) with `update_sent`. The carrier `StreamProtocol` holds the
//! `StreamState` fields they touch; the log reader and the backoff consumer stay the host's, behind the host
//! helpers below, whose contracts are host rows (coupling.md §2.12, §10).
//!
//! [fix, F-O1] On branch `openraft-fix` the body is no longer upstream's: the commit is read before the leader check
//! (`verus_glue::read_commit_then_accepted`, K row 60), which discharges finding row 3 (`../../docs/ghost-log/openraft/
//! fixes.md`). The same change is the upstream patch `scripts/bench/openraft/witness/f_o1_fix.patch`.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::errors::ReplicationClosed;
use crate::ports::openraft::log_id_range::LogIdRange;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::raft::AppendEntriesRequest;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::replication::event_watcher::EventWatcher;
use crate::ports::openraft::replication::payload::Payload;
use crate::ports::openraft::replication::replication_context::ReplicationContext;
use crate::ports::openraft::type_config::alias::EntryOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::LogIdOptionExt;
use vstd::prelude::*;

verus! {

/// The `StreamState` fields the lifted methods touch (`replication/stream_state.rs:33-56`, same names and types; the
/// log reader and the backoff consumer are the host's).
pub struct StreamProtocol {
    pub replication_context: ReplicationContext,
    pub event_watcher: EventWatcher,
    pub payload: Option<Payload>,
    pub inflight_id: Option<InflightId>,
    /// [port, A24] The stream's send record (`protocol/ghost_log_io.rs`): the components of every request it handed
    /// its task to send. Ghost; extended by `next_request` only (`scripts/io_boundary_lint.py`).
    pub gsent: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::openraft::coupling::wire::TIo>>,
}

impl StreamProtocol {
    /// [O4-8] Host: `StreamState::get_log_id_range` (waits on the published submitted id; TO5: called, not awaited).
    #[verifier::external_body]
    fn get_log_id_range(&mut self) -> Option<LogIdRange>
        ensures self.replication_context == old(self).replication_context, self.gsent == old(self).gsent,   // [A24] the host code has no access to the ghost record
    {
        unimplemented!("host: replication/stream_state.rs get_log_id_range")
    }

    /// [O4-8] Host: `StreamState::read_log_entries` (reads the entries from the log store).
    #[verifier::external_body]
    fn read_log_entries(&mut self, log_id_range: LogIdRange) -> (r: Result<(Vec<EntryOf>, LogIdRange), StorageError>)
        // [K row 53] the log store returns the requested range's entries in order, from right after `prev`
        ensures self.replication_context == old(self).replication_context, self.gsent == old(self).gsent,   // [A24] the host code has no access to the ghost record
            match r {
            Ok((es, rng)) => rng.prev == log_id_range.prev
                && (es.len() > 0 ==> <EntryOf as RaftEntry>::log_id_spec(&es@[0]).index == <Option<LogIdOf> as LogIdOptionExt>::next_index_spec(&log_id_range.prev))
                && crate::ports::openraft::coupling::stream::seg_consecutive(log_id_range.prev, es@),   // [O10-14] consecutively
            Err(_) => true,
        },
    {
        unimplemented!("host: replication/stream_state.rs read_log_entries")
    }

    /// [O4-8] Host: `StreamState::backoff_if_enabled`.
    #[verifier::external_body]
    fn backoff_if_enabled(&mut self)
        ensures self.replication_context == old(self).replication_context, self.gsent == old(self).gsent,   // [A24] the host code has no access to the ghost record
    {
        unimplemented!("host: replication/stream_state.rs backoff_if_enabled")
    }
}

// The methods of the `impl` below are verbatim from `replication/stream_state.rs`.

impl StreamProtocol {
    /// Generates the next AppendEntries request from the current log range.
    ///
    /// Returns `Ok(None)` when there are no more entries to send.
    /// After each call, the payload is advanced or cleared according to its completion rule.
    pub(crate) fn next_request(&mut self) -> (r: Result<Option<AppendEntriesRequest>, ReplicationClosed>)
        // [O4-8] the request's commit is one the leader of the stream's vote published (coupling.md §2.12)
        ensures r matches Ok(Some(req)) ==> crate::ports::openraft::coupling::stream::stream_commit_ok(old(self).replication_context.leader_vote.leader_id, req.leader_commit),
            // [O10-14] IOMatch at the stream, the entries half: every component the follower may read the request as is a
            // send the leader recorded, at a state of the stream's vote (K row 57 for where the values come from)
            r matches Ok(Some(req)) ==> exists|e: crate::ports::openraft::engine::Engine| #[trigger] crate::ports::openraft::coupling::stream::stream_snapshot(e, old(self).replication_context.leader_vote.leader_id, old(self).replication_context.target, req.prev_log_id, req.entries@)
                && crate::ports::openraft::coupling::stream::stream_sent(e, req.vote, old(self).replication_context.target,
                    crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })
                // [A24] and those components are what the stream's send record gained (IOMatch at the hand-over)
                && crate::protocol::ghost_log_io::sent_gains(old(self).gsent@@, self.gsent@@, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::stream::stream_menu(e, req.vote, old(self).replication_context.target,
                    crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }, req.leader_commit),
                    crate::ports::openraft::coupling::stream::stream_pmsg(req.vote, crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })))
                && crate::ports::openraft::coupling::wire::closed(e.state.universe(), e.state.gc().my_id, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::stream::stream_menu(e, req.vote, old(self).replication_context.target,
                    crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }, req.leader_commit),
                    crate::ports::openraft::coupling::stream::stream_pmsg(req.vote, crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })))   // [A24, phase 2, step 3] tagged with the request, with every payload reading of it
                && crate::ports::openraft::coupling::heartbeat::wires_sent(e.state.glog(), crate::ports::openraft::coupling::stream::stream_menu(e, req.vote, old(self).replication_context.target,
                    crate::ports::openraft::raft::message::LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }, req.leader_commit)),   // [A24, phase 2] every one a send the leader recorded
            !(r matches Ok(Some(_))) ==> crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@),   // [A24] no request, nothing handed out
    {
        // An empty range still sends one RPC and is then cleared by `update_sent()`.
        let Some(log_id_range) = self.get_log_id_range() else {
            return Ok(None);
        };

        crate::ports::openraft::shims::tracing::debug!("{}: log_id_range: {}", func_name!(), log_id_range);

        let res = self.read_log_entries(log_id_range);
        let (entries, sending_range) = match res {
            Ok(x) => x,
            Err(sto_err) => {
                crate::ports::openraft::shims::tracing::error!("{} replication to target={}", sto_err, self.replication_context.target);

                crate::ports::openraft::shims::verus_glue::notify_storage_error(&self.replication_context, sto_err);
                return Err(ReplicationClosed::new("storage error"));
            }
        };

        // [fix, F-O1] The commit is read before the leader check (upstream reads it after, into the request). The
        // core publishes a new leader's accepted io before that leader's first commit, so a commit read here that
        // a later leader published fails the check below, and the request is dropped (K row 60).
        let (leader_commit, accepted_io): (Option<LogIdOf>, IOId) = crate::ports::openraft::shims::verus_glue::read_commit_then_accepted(&mut self.event_watcher);   // [fix, F-O1; T3]
        if self.replication_context.leader_changed(&accepted_io) {
            return Ok(None);
        }

        self.update_sent(&sending_range);

        let payload: AppendEntriesRequest = AppendEntriesRequest {
            vote: self.replication_context.leader_vote.clone().into_vote(),
            prev_log_id: sending_range.prev.clone(),
            // Marking the commit as seen keeps the pending `committed_rx.changed()` from forcing a
            // second, entry-less request that carries this same commit. A commit that advances
            // after this read stays unseen and gets a request of its own.
            leader_commit,   // [fix, F-O1] read before the leader check
            entries,
        };

        // [fix, F-O1] the commit was read before the check, so it is one the leader of the accepted io published (K row
        // 60), and the check passed, so that leader is the stream's: finding row 3 is discharged.
        proof { assert(crate::ports::openraft::coupling::stream::stream_commit_ok(self.replication_context.leader_vote.leader_id, payload.leader_commit)); }
        // [O10-14, K row 57] the entries half: the values came from one state of the stream's leader; that the request's
        // components are sends it recorded is proved
        proof {
            let v = self.replication_context.leader_vote.leader_id;
            let target = self.replication_context.target;
            // [K row 57] a stream's request comes from one state of its leader: once the stream at vote `v` has passed its
            // leader check, some step boundary of this node at `v`, leading, holds the range's `prev` and the entries the
            // store returned, and the target is another member. Why: the reads happened while the vote stayed `v` (it was
            // `v` when the core spawned the stream, it is `v` at the check, votes only grow); at one vote a leader's log
            // only grows (no other leader can cut it); the store returns what the core appended. The row says where the
            // values come from; that they are recorded sends is `lemma_stream_sent`'s (coupling.md §2.12, §10).
            crate::ports::openraft::shims::verus_glue::boundary_row(57, exists|e: crate::ports::openraft::engine::Engine| #[trigger] crate::ports::openraft::coupling::stream::stream_snapshot(e, v, target, payload.prev_log_id, payload.entries@) && crate::ports::openraft::coupling::stream::stream_commit_in(e, payload.leader_commit));   // [A24, phase 2] and that state's commit holds the request's (the commit was published at `v` at some boundary, commits only grow at one vote: the later of the two boundaries holds both)
            let e = choose|e: crate::ports::openraft::engine::Engine| #[trigger] crate::ports::openraft::coupling::stream::stream_snapshot(e, v, target, payload.prev_log_id, payload.entries@) && crate::ports::openraft::coupling::stream::stream_commit_in(e, payload.leader_commit);
            let seg = crate::ports::openraft::raft::message::LogSegment { prev_log_id: payload.prev_log_id, entries: payload.entries };
            assert(payload.vote.leader_id == v);
            crate::ports::openraft::coupling::stream::lemma_stream_sent(e, payload.vote, target, seg);
            // [port, A24] the send wrapper for the stream: the request's components join its send record
            crate::ports::openraft::coupling::stream::lemma_stream_menu_sent(e, payload.vote, target, seg, payload.leader_commit);
            crate::ports::openraft::coupling::stream::lemma_stream_menu_closed(e, payload.vote, target, seg, payload.leader_commit);
            self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::stream::stream_menu(e, payload.vote, target, seg, payload.leader_commit), crate::ports::openraft::coupling::stream::stream_pmsg(payload.vote, seg)));   // [A24, phase 2] the entry components, the commit shares, the read probes
        }
        if let Some(first) = payload.entries.first() {
            crate::ports::openraft::shims::verus_glue::debug_assert_eq!(
                payload.prev_log_id.next_index(),
                first.index(),
                "expect AppendEntries prev_log_id({}) to be immediately before the first entry at index {}",
                payload.prev_log_id.display(),
                first.index()
            );
        }

        let entry_count = payload.entries.len() as u64;
        self.replication_context.replicate_batch.record(entry_count);

        crate::ports::openraft::shims::tracing::debug!("next_request: AppendEntries: {}", payload);

        self.backoff_if_enabled();

        Ok(Some(payload))
    }

    /// Advances the payload after generating a request through `sent`.
    ///
    /// Clears the payload when its completion rule is satisfied.
    fn update_sent(&mut self, sent: &LogIdRange)
        ensures self.replication_context == old(self).replication_context, self.event_watcher == old(self).event_watcher, self.gsent == old(self).gsent,   // [O4-8]
    {
        let sent_last = sent.last.clone();

        let Some(payload) = self.payload.take() else {
            return;
        };

        self.payload = payload.update_sent(sent_last);
    }

}

} // verus!
