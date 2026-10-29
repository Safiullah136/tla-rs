//! Port of openraft `openraft/src/storage/log_reader_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::RaftLogReader;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::errors::StorageIOResult;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::LogIdOf;

/// Extension trait for [`RaftLogReader`] providing convenience methods for log access.
pub trait RaftLogReaderExt: RaftLogReader
{
    /// Try to get a log entry.
    ///
    /// It does not return an error if the log entry at `log_index` is not found.
    async fn try_get_log_entry(&mut self, log_index: u64) -> Result<Option<<C as crate::ports::openraft::RaftTypeConfig>::Entry>, StorageError> {
        let mut res = self.try_get_log_entries(log_index..(log_index + 1)).await.sto_read_logs()?;
        Ok(res.pop())
    }

    /// Get the log id of the entry at `index`.
    async fn get_log_id(&mut self, log_index: u64) -> Result<LogIdOf, StorageError> {
        let entries = self.try_get_log_entries(log_index..=log_index).await.sto_read_logs()?;

        if entries.is_empty() {
            return Err(StorageError::read_log_at_index(
                log_index,
                C::err_from_string("log entry not found"),
            ));
        }

        Ok(entries[0].log_id())
    }
}

impl<LR> RaftLogReaderExt for LR
where
    LR: RaftLogReader + ?Sized,
{
}
