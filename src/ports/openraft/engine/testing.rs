#![verifier::external]
// [O6] Test support: openraft's `engine/testing.rs` for the port's one type configuration (the port is
// monomorphized to `C`, which is openraft's `UTConfig` with `EmptyNode` for the node type).
use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::vote::RaftLeaderIdExt;

/// The unit tests' type configuration.
pub(crate) type UTConfig = C;

/// Type alias for the LeaderId used in unit tests.
pub(crate) type UTLeaderId = crate::ports::openraft::vote::leader_id::leader_id_adv::LeaderId<u64, u64>;

/// Type alias for the CommittedLeaderId used in unit tests (`Committed = Self` for `leader_id_adv`).
pub(crate) type UtClid = UTLeaderId;

/// Builds a log id, for testing purposes.
pub(crate) fn log_id(term: u64, node_id: u64, index: u64) -> LogIdOf {
    LogIdOf::new(<LeaderIdOf as RaftLeaderIdExt>::new_committed(term, node_id), index)
}

/// Any collection as the `Vec` the port's T4 signatures take (generic, so a closure parameter's type is
/// inferred at the call).
pub(crate) fn to_vec<T, I: IntoIterator<Item = T>>(i: I) -> Vec<T> {
    i.into_iter().collect()
}

/// The ids of one leader as the port's `LeaderLogIds` range (openraft passes them as a list; T4).
pub(crate) fn leader_log_ids_of(ids: Vec<LogIdOf>) -> crate::ports::openraft::engine::leader_log_ids::LeaderLogIds<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf> {
    let first = ids.first().expect("non-empty");
    let last = ids.last().expect("non-empty");
    crate::ports::openraft::engine::leader_log_ids::LeaderLogIds::new(first.leader_id, first.index, last.index)
}

/// Create a blank log entry for test (openraft's `testing::blank_ent`).
pub(crate) fn blank_ent(term: u64, node_id: u64, index: u64) -> crate::ports::openraft::type_config::alias::EntryOf {
    <crate::ports::openraft::type_config::alias::EntryOf as crate::ports::openraft::entry::RaftEntry>::new_blank(log_id(term, node_id, index))
}
