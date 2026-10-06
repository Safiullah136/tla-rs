//! Port of openraft `openraft/src/engine/command_scheduler.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::engine_output::EngineOutput;
use crate::ports::openraft::storage::RaftStateMachine;
use vstd::prelude::*;

verus! {

/// Scheduler for reorganizing commands to improve I/O performance.
///
/// This scheduler optimizes the command queue by batching related operations together,
/// reducing the number of I/O operations and improving throughput.
pub(crate) struct CommandScheduler<'a>
{
    pub config: &'a Config,
    pub output: &'a mut EngineOutput,
}

impl<'a> CommandScheduler<'a>
{
    pub(crate) fn new(config: &'a Config, output: &'a mut EngineOutput) -> Self {
        Self { config, output }
    }

    /// Merge consecutive `AppendEntries` commands at the front of the queue.
    ///
    /// This reduces storage I/O by combining multiple small writes into a single larger write.
    /// Only merges commands with the same `committed_vote` (i.e., from the same leader term).
    /// Stops when:
    /// - A non-AppendEntries command is encountered
    /// - A different leader's command is encountered
    /// - The total entry count reaches `config.max_append_entries`
    ///
    /// The entry limit prevents creating excessively large batches that could cause
    /// high latency in storage operations.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    pub(crate) fn merge_front_append_entries(&mut self) {
        let max_entries = self.config.max_append_entries();
        let commands = &mut self.output.commands;

        let Some(c) = commands.pop_front() else {
            return;
        };

        let Command::AppendEntries {
            committed_vote,
            mut entries,
        } = c
        else {
            commands.push_front(c);
            return;
        };

        let mut n: u64 = 0;

        while let Some(next) = commands.pop_front() {
            match next {
                Command::AppendEntries {
                    committed_vote: next_vote,
                    entries: next_entries,
                } if next_vote == committed_vote && entries.len() as u128 + next_entries.len() as u128 <= max_entries as u128 => {
                    n = n.wrapping_add(1);
                    for entry in next_entries.into_iter() {
                        entries.push(entry);
                    }
                }
                _ => {
                    commands.push_front(next);
                    break;
                }
            }
        }

        crate::ports::openraft::shims::tracing::debug!(
            "CommandScheduler: merged {} AppendEntries, entries size: {}",
            n,
            entries.len()
        );

        commands.push_front(Command::AppendEntries {
            committed_vote,
            entries,
        });
    }
}

#[cfg(test)]
mod tests {
    use crate::ports::openraft::type_config_impl::C;
    use super::CommandScheduler;
    use crate::ports::openraft::batch::Batch;
    use crate::ports::openraft::config::Config;
    use crate::ports::openraft::engine::Command;
    use crate::ports::openraft::engine::engine_output::EngineOutput;
    use crate::ports::openraft::engine::testing::UTConfig;
    use crate::ports::openraft::engine::testing::UTLeaderId;
    use crate::ports::openraft::impls::Vote;
    use crate::ports::openraft::testing::blank_ent;
    use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

    type C = UTConfig;

    fn committed_vote(term: u64, node_id: u64) -> crate::ports::openraft::vote::committed::CommittedVote<UTLeaderId> {
        Vote::<UTLeaderId>::new(term, node_id).to_committed()
    }

    fn config_with_max_append(max_append_entries: u64) -> Config {
        Config {
            max_append_entries: Some(max_append_entries),
            ..Default::default()
        }
    }

    #[test]
    fn test_merge_empty_queue() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();
        crate::ports::openraft::shims::verus_glue::assert!(output.commands.is_empty());
    }

    #[test]
    fn test_merge_single_command() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1)]),
        });
        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();
        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 1);
    }

    #[test]
    fn test_merge_front_not_append_entries() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::SaveVote { vote: Vote::new(1, 0) });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1)]),
        });
        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();
        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 2);
    }

    #[test]
    fn test_merge_consecutive_same_vote() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 2)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 3)]),
        });

        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();

        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 1);
        if let Command::AppendEntries { entries, .. } = &output.commands[0] {
            crate::ports::openraft::shims::verus_glue::assert_eq!(entries.len(), 3);
        } else {
            crate::ports::openraft::shims::verus_glue::panic!("Expected AppendEntries");
        }
    }

    #[test]
    fn test_merge_stops_at_different_vote() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(2, 0), // Different vote
            entries: Batch::of([blank_ent::<UTConfig>(2, 0, 2)]),
        });

        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();

        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 2);
    }

    #[test]
    fn test_merge_stops_at_non_append_entries() {
        let config = Config::default();
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 2)]),
        });
        output.push_command(Command::SaveVote { vote: Vote::new(1, 0) });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 3)]),
        });

        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();

        // First two AppendEntries merged, SaveVote and last AppendEntries remain
        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 3);
        if let Command::AppendEntries { entries, .. } = &output.commands[0] {
            crate::ports::openraft::shims::verus_glue::assert_eq!(entries.len(), 2);
        } else {
            crate::ports::openraft::shims::verus_glue::panic!("Expected AppendEntries");
        }
    }

    #[test]
    fn test_merge_stops_at_max_entries() {
        // Limit to 3 entries: first command has 2, second has 1, third would exceed
        let config = config_with_max_append(3);
        let mut output: EngineOutput = EngineOutput::new(8);
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 1), blank_ent::<UTConfig>(1, 0, 2)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 3)]),
        });
        output.push_command(Command::AppendEntries {
            committed_vote: committed_vote(1, 0),
            entries: Batch::of([blank_ent::<UTConfig>(1, 0, 4)]),
        });

        let mut scheduler = CommandScheduler::new(&config, &mut output);
        scheduler.merge_front_append_entries();

        // First two merged (3 entries), third remains separate
        crate::ports::openraft::shims::verus_glue::assert_eq!(output.commands.len(), 2);
        if let Command::AppendEntries { entries, .. } = &output.commands[0] {
            crate::ports::openraft::shims::verus_glue::assert_eq!(entries.len(), 3);
        } else {
            crate::ports::openraft::shims::verus_glue::panic!("Expected AppendEntries");
        }
    }
}

} // verus!
