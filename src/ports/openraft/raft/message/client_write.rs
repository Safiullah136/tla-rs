//! Port of openraft `openraft/src/raft/message/client_write.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;
use std::fmt::Debug;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::errors::ClientWriteError;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// The result of a write request to Raft.
pub type ClientWriteResult = Result<ClientWriteResponse, ClientWriteError>;

/// The response to a client-request.
#[cfg_attr(
    feature = "serde",
    derive(serde::Deserialize, serde::Serialize),
    serde(bound = "<C as crate::ports::openraft::RaftTypeConfig>::R: crate::ports::openraft::AppDataResponse")
)]
pub struct ClientWriteResponse {
    /// The id of the log that is applied.
    pub log_id: LogIdOf,

    /// Application specific response data.
    pub data: <C as crate::ports::openraft::RaftTypeConfig>::R,

    /// If the log entry is a change-membership entry.
    pub membership: Option<Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>>,
}

impl ClientWriteResponse
{
    /// Create a new instance of `ClientWriteResponse`.
    #[allow(dead_code)]
    pub(crate) fn new_app_response(log_id: LogIdOf, data: <C as crate::ports::openraft::RaftTypeConfig>::R) -> Self {
        Self {
            log_id,
            data,
            membership: None,
        }
    }

    pub fn log_id(&self) -> &LogIdOf {
        &self.log_id
    }

    pub fn response(&self) -> &<C as crate::ports::openraft::RaftTypeConfig>::R {
        &self.data
    }

    /// Return membership config if the log entry is a change-membership entry.
    pub fn membership(&self) -> &Option<Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>> {
        &self.membership
    }
}

#[verifier::external]
impl Debug for ClientWriteResponse
where <C as crate::ports::openraft::RaftTypeConfig>::R: Debug
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientWriteResponse")
            .field("log_id", &self.log_id)
            .field("data", &self.data)
            .field("membership", &self.membership)
            .finish()
    }
}

#[verifier::external]
impl fmt::Display for ClientWriteResponse
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "ClientWriteResponse{{log_id:{}, membership:{}}}",
            self.log_id,
            self.membership.display()
        )
    }
}

} // verus!
