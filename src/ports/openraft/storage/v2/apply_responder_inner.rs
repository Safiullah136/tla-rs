//! Port of openraft `openraft/src/storage/v2/apply_responder_inner.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::type_config::alias::LogIdOf;

/// Internal implementation of [`ApplyResponder`](super::ApplyResponder).
pub(crate) enum ApplyResponderInner {
    /// Normal entry response without membership change.
    Normal {
        log_id: LogIdOf,
        responder: CoreResponder,
    },

    /// Entry response with membership change.
    Membership {
        log_id: LogIdOf,
        membership: Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>,
        responder: CoreResponder,
    },
}

impl ApplyResponderInner {
    /// Send the response after applying an entry.
    pub(crate) fn send(self, response: <C as crate::ports::openraft::RaftTypeConfig>::R) {
        use crate::ports::openraft::raft::ClientWriteResponse;
        use crate::ports::openraft::raft::responder::Responder as ResponderTrait;

        match self {
            ApplyResponderInner::Normal { log_id, responder } => {
                let res = Ok(ClientWriteResponse {
                    log_id,
                    data: response,
                    membership: None,
                });
                responder.on_complete(res);
            }
            ApplyResponderInner::Membership {
                log_id,
                membership,
                responder,
            } => {
                let res = Ok(ClientWriteResponse {
                    log_id,
                    data: response,
                    membership: Some(membership),
                });
                responder.on_complete(res);
            }
        }
    }
}
