//! Port of openraft `openraft/src/engine/command_name.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::type_config_impl::C;
use vstd::prelude::*;

verus! {
/// Enum representing the name of each `sm::Command` variant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SMCommandName {
    BuildSnapshot,
    GetSnapshot,
    InstallFullSnapshot,
    Apply,
    ExternalFunc,
}

/// Enum representing the name of each `Command` variant.
///
/// This provides an efficient way to identify command types without
/// string comparisons, useful for logging, metrics, and debugging.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CommandName {
    UpdateIOProgress,
    AppendEntries,
    ReplicateCommitted,
    BroadcastHeartbeat,
    SaveCommittedAndApply,
    Replicate,
    ReplicateSnapshot,
    BroadcastTransferLeader,
    CloseReplicationStreams,
    FailPendingReads,
    RebuildReplicationStreams,
    SaveVote,
    SendVote,
    SendPreVote,
    PurgeLog,
    TruncateLog,
    StateMachine(SMCommandName),
    Respond,
}

#[cfg(test)]
mod tests {
    use crate::ports::openraft::type_config_impl::C;
    use super::CommandName;
    use super::SMCommandName;
    use crate::ports::openraft::batch::Batch;
    use crate::ports::openraft::core::sm;
    use crate::ports::openraft::engine::Command;
    use crate::ports::openraft::engine::TargetProgress;
    use crate::ports::openraft::engine::testing::UTConfig;
    use crate::ports::openraft::engine::testing::UTLeaderId;
    use crate::ports::openraft::engine::testing::log_id;
    use crate::ports::openraft::impls::Vote;
    use crate::ports::openraft::progress::entry::ProgressEntry;
    use crate::ports::openraft::progress::inflight_id::InflightId;
    use crate::ports::openraft::progress::stream_id::StreamId;
    use crate::ports::openraft::raft::VoteRequest;
    use crate::ports::openraft::raft::message::TransferLeaderRequest;
    use crate::ports::openraft::raft_state::IOId;
    use crate::ports::openraft::replication::ReplicationSessionId;
    use crate::ports::openraft::replication::replicate::Replicate;
    use crate::ports::openraft::vote::committed::CommittedVote;
    use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

    type C = UTConfig;

    fn committed_vote(term: u64, node_id: u64) -> CommittedVote<UTLeaderId> {
        Vote::<UTLeaderId>::new(term, node_id).to_committed()
    }

    #[test]
    fn test_command_name() {
        let cv = committed_vote(1, 0);

        // UpdateIOProgress
        let cmd: Command = Command::UpdateIOProgress {
            when: None,
            io_id: IOId::new_log_io(cv.clone(), Some(log_id(1, 0, 1))),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::UpdateIOProgress);

        // AppendEntries
        let cmd: Command = Command::AppendEntries {
            committed_vote: cv.clone(),
            entries: Batch::of([]),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::AppendEntries);

        // ReplicateCommitted
        let cmd: Command = Command::ReplicateCommitted { committed: None };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::ReplicateCommitted);

        // BroadcastHeartbeat
        let cmd: Command = Command::BroadcastHeartbeat {
            session_id: ReplicationSessionId::new(cv.clone(), None),
            bypass_min_interval: false,
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::BroadcastHeartbeat);

        // SaveCommittedAndApply
        let cmd: Command = Command::SaveCommittedAndApply {
            already_applied: None,
            upto: log_id(1, 0, 1),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::SaveCommittedAndApply);

        // Replicate
        let cmd: Command = Command::Replicate {
            target: 1,
            req: Replicate::new_probe(
                crate::ports::openraft::log_id_range::LogIdRange::new(None, Some(log_id(1, 0, 1))),
                InflightId::new(1),
            ),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::Replicate);

        // ReplicateSnapshot
        let cmd: Command = Command::ReplicateSnapshot {
            leader_vote: cv.clone(),
            target: 1,
            inflight_id: InflightId::new(1),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::ReplicateSnapshot);

        // BroadcastTransferLeader
        let cmd: Command = Command::BroadcastTransferLeader {
            req: TransferLeaderRequest::new(Vote::new(1, 0), 1, None),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::BroadcastTransferLeader);

        // CloseReplicationStreams
        let cmd: Command = Command::CloseReplicationStreams;
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::CloseReplicationStreams);

        // FailPendingReads
        let cmd: Command = Command::FailPendingReads;
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::FailPendingReads);

        // RebuildReplicationStreams
        let cmd: Command = Command::RebuildReplicationStreams {
            leader_vote: cv.clone(),
            targets: vec![TargetProgress {
                target: 1,
                target_node: (),
                progress: ProgressEntry::empty(1, StreamId::new(1), 1),
            }],
            close_old_streams: false,
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::RebuildReplicationStreams);

        // SaveVote
        let cmd: Command = Command::SaveVote { vote: Vote::new(1, 0) };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::SaveVote);

        // SendVote
        let cmd: Command = Command::SendVote {
            vote_req: VoteRequest::new(Vote::new(1, 0), None),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::SendVote);

        // PurgeLog
        let cmd: Command = Command::PurgeLog { upto: log_id(1, 0, 1) };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::PurgeLog);

        // TruncateLog
        let cmd: Command = Command::TruncateLog {
            after: Some(log_id(1, 0, 1)),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::TruncateLog);

        // Respond - skip as it requires a oneshot sender
    }

    #[test]
    fn test_sm_command_name() {
        // BuildSnapshot
        let cmd: sm::Command = sm::Command::build_snapshot();
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), SMCommandName::BuildSnapshot);

        // Apply
        let cmd: sm::Command = sm::Command::apply(log_id(1, 0, 1), log_id(1, 0, 2), vec![]);
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), SMCommandName::Apply);

        // GetSnapshot and InstallFullSnapshot require channels/data
        // Test via StateMachine command wrapper
        let cmd: Command = Command::StateMachine {
            command: sm::Command::build_snapshot(),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::StateMachine(SMCommandName::BuildSnapshot));

        let cmd: Command = Command::StateMachine {
            command: sm::Command::apply(log_id(1, 0, 1), log_id(1, 0, 2), vec![]),
        };
        crate::ports::openraft::shims::verus_glue::assert_eq!(cmd.name(), CommandName::StateMachine(SMCommandName::Apply));
    }

    #[test]
    fn test_command_name_as_str() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::UpdateIOProgress.as_str(), "UpdateIOProgress");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::AppendEntries.as_str(), "AppendEntries");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::ReplicateCommitted.as_str(), "ReplicateCommitted");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::BroadcastHeartbeat.as_str(), "BroadcastHeartbeat");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::SaveCommittedAndApply.as_str(), "SaveCommittedAndApply");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::Replicate.as_str(), "Replicate");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::ReplicateSnapshot.as_str(), "ReplicateSnapshot");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::BroadcastTransferLeader.as_str(), "BroadcastTransferLeader");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::CloseReplicationStreams.as_str(), "CloseReplicationStreams");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::FailPendingReads.as_str(), "FailPendingReads");
        crate::ports::openraft::shims::verus_glue::assert_eq!(
            CommandName::RebuildReplicationStreams.as_str(),
            "RebuildReplicationStreams"
        );
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::SaveVote.as_str(), "SaveVote");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::SendVote.as_str(), "SendVote");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::PurgeLog.as_str(), "PurgeLog");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::TruncateLog.as_str(), "TruncateLog");
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::Respond.as_str(), "Respond");

        // StateMachine delegates to SMCommandName
        crate::ports::openraft::shims::verus_glue::assert_eq!(
            CommandName::StateMachine(SMCommandName::BuildSnapshot).as_str(),
            "SM::BuildSnapshot"
        );
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::StateMachine(SMCommandName::Apply).as_str(), "SM::Apply");
    }

    #[test]
    fn test_sm_command_name_as_str() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::BuildSnapshot.as_str(), "SM::BuildSnapshot");
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::GetSnapshot.as_str(), "SM::GetSnapshot");
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::InstallFullSnapshot.as_str(), "SM::InstallFullSnapshot");
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::Apply.as_str(), "SM::Apply");
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::ExternalFunc.as_str(), "SM::ExternalFunc");
    }

    #[test]
    #[verifier::loop_isolation(false)]
    fn test_sm_command_name_index() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(SMCommandName::COUNT, SMCommandName::ALL.len());

        for (i, name) in SMCommandName::ALL.iter().enumerate() {
            crate::ports::openraft::shims::verus_glue::assert_eq!(
                name.index(),
                i,
                "SMCommandName::{:?} index mismatch: expected {}, got {}",
                name,
                i,
                name.index()
            );
        }
    }

    #[test]
    #[verifier::loop_isolation(false)]
    fn test_command_name_index() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(CommandName::COUNT, CommandName::ALL.len());

        for (i, name) in CommandName::ALL.iter().enumerate() {
            crate::ports::openraft::shims::verus_glue::assert_eq!(
                name.index(),
                i,
                "CommandName::{:?} index mismatch: expected {}, got {}",
                name,
                i,
                name.index()
            );
        }
    }
}

} // verus!
