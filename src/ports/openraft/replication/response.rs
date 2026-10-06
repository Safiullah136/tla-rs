//! Port of openraft `openraft/src/replication/response.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplayResultExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// The response of replication command.
///
/// Update the `matched` log id of a replication target.
/// Sent by a replication task `ReplicationCore`.
#[derive(Debug, Clone)]
pub(crate) struct Progress
{
    /// The ID of the target node for which the match index is to be updated.
    pub(crate) target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The request by this leader has been successfully handled by the target node
    /// or an error in string.
    ///
    /// A successful result can still be log matching or log conflicting.
    /// In either case, the request is considered accepted, i.e., this leader is still valid to
    /// the target node.
    ///
    /// The result also tracks the time when this request is sent.
    pub(crate) result: Result<ReplicationResult, String>,
}

#[verifier::external]
impl fmt::Display for Progress
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "replication::Progress: target={}, result: {}",
            self.target,
            self.result.display(),
        )
    }
}

/// Result of an append-entries replication
///
/// Ok for matching, Err for conflict.
#[derive(Clone, Debug)]
pub(crate) struct ReplicationResult(pub(crate) Result<Option<LogIdOf>, LogIdOf>);

#[verifier::external]
impl fmt::Display for ReplicationResult
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Ok(matching) => write!(f, "(Match:{})", matching.display()),
            Err(conflict) => write!(f, "(Conflict:{})", conflict),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::ports::openraft::engine::testing::UTConfig;
    use crate::ports::openraft::engine::testing::log_id;
    use crate::ports::openraft::replication::response::ReplicationResult;

    #[test]
    #[verifier::external_body]
    fn test_replication_result_display() {
        let result = ReplicationResult::<UTConfig>(Ok(Some(log_id(1, 2, 3))));
        let want = format!("(Match:{})", log_id(1, 2, 3));
        crate::ports::openraft::shims::verus_glue::assert!(result.to_string().ends_with(&want), "{}", result.to_string());

        let result = ReplicationResult::<UTConfig>(Err(log_id(1, 2, 3)));
        let want = format!("(Conflict:{})", log_id(1, 2, 3));
        crate::ports::openraft::shims::verus_glue::assert!(result.to_string().ends_with(&want), "{}", result.to_string());
    }
}

} // verus!
