//! Port of openraft `openraft/src/progress/inflight/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

#[cfg(test)]
mod tests;

use std::error::Error;
use std::fmt::Display;
use std::fmt::Formatter;

use crate::ports::openraft::shims::validit::Validate;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::log_id_range::LogIdRange;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// The inflight data being transmitting from leader to a follower/learner.
///
/// If inflight data is non-None, it's waiting for responses from a follower/learner.
/// The follower/learner responds with either `ack()` or `conflict()` to update the state of
/// inflight data.
#[derive(Clone, Copy, Debug)]
#[derive(PartialEq, Eq)]
pub enum Inflight
{
    None,

    /// Waiting for an acknowledgement of logs from `(prev, last]`.
    ///
    /// Completes when a response acknowledges `prev` or a later log. Used for matching-point
    /// probes and the leader's local progress update, which acknowledges the entire range
    /// immediately.
    Probe {
        log_id_range: LogIdRange,
        inflight_id: InflightId,
    },

    /// Replicating logs after `prev` with no upper bound (streaming mode).
    ///
    /// Unlike `Probe` which replicates a fixed range, `LogsSince` represents
    /// open-ended streaming replication. The `prev` advances as logs are
    /// acknowledged by the follower.
    LogsSince {
        prev: Option<LogIdOf>,
        inflight_id: InflightId,
    },

    /// Replicating a snapshot.
    Snapshot {
        inflight_id: InflightId,
    },
}


#[verifier::external]
impl Validate for Inflight
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        match self {
            Inflight::None => Ok(()),
            Inflight::Probe { log_id_range: r, .. } => r.validate(),
            Inflight::LogsSince { .. } => Ok(()),
            Inflight::Snapshot { .. } => Ok(()),
        }
    }
}

#[verifier::external]
impl Display for Inflight
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Inflight::None => write!(f, "None"),
            Inflight::Probe {
                log_id_range: r,
                inflight_id,
            } => write!(f, "Probe:{}, inflight_id:{}", r, inflight_id),
            Inflight::LogsSince { prev, inflight_id } => {
                write!(f, "LogsSince:{:?}, inflight_id:{}", prev, inflight_id)
            }
            Inflight::Snapshot { inflight_id } => write!(f, "Snapshot, inflight_id:{}", inflight_id),
        }
    }
}

impl Inflight
{
    /// Create inflight state for probing a matching log id.
    pub(crate) fn probe(prev: Option<LogIdOf>, last: Option<LogIdOf>, inflight_id: InflightId) -> (r: Self)
        ensures   // [contract audit, B row 15] a non-empty range gives a probe
            <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&prev, &last) == Some(core::cmp::Ordering::Less) ==> !(r is None),
    {
        #![allow(clippy::nonminimal_bool)]
        if !(prev < last) {
            Self::None
        } else {
            Self::Probe {
                log_id_range: LogIdRange::new(prev, last),
                inflight_id,
            }
        }
    }

    /// Create inflight state for sending snapshot.
    pub(crate) fn snapshot(inflight_id: InflightId) -> (r: Self)
        ensures r == (Inflight::Snapshot { inflight_id }),   // [contract audit, B row 15]
    {
        Self::Snapshot { inflight_id }
    }

    /// Create inflight state for streaming logs after a given log id.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn logs_since(prev: Option<LogIdOf>, inflight_id: InflightId) -> Self {
        Self::LogsSince { prev, inflight_id }
    }

    #[allow(dead_code)]
    pub(crate) fn with_id(self, id: u64) -> Self {
        match self {
            Inflight::None => Inflight::None,
            Inflight::Probe {
                log_id_range,
                inflight_id: _,
            } => Inflight::Probe {
                log_id_range,
                inflight_id: InflightId::new(id),
            },
            Inflight::Snapshot { inflight_id: _ } => Inflight::Snapshot {
                inflight_id: InflightId::new(id),
            },
            Inflight::LogsSince { prev, inflight_id: _ } => Inflight::LogsSince {
                prev,
                inflight_id: InflightId::new(id),
            },
        }
    }

    pub(crate) fn is_none(&self) -> bool {
        &Inflight::None == self
    }

    // test it if used
    #[allow(dead_code)]
    pub(crate) fn is_probe(&self) -> bool {
        matches!(self, Inflight::Probe { .. })
    }

    pub(crate) fn is_logs_since(&self) -> bool {
        matches!(self, Inflight::LogsSince { .. })
    }

    // test it if used
    #[allow(dead_code)]
    pub(crate) fn is_sending_snapshot(&self) -> bool {
        matches!(self, Inflight::Snapshot { .. })
    }

    /// Update inflight state when log up to `upto` is acknowledged by a follower/learner.
    ///
    /// Returns `true` if the ack matched the current inflight request and was applied; `false` if
    /// it was stale and ignored. An ack is stale when its `from_inflight_id` does not match the
    /// current request, or when there is no inflight request at all ([`Inflight::None`]): in
    /// pipeline ([`Inflight::LogsSince`]) mode several acks share one [`InflightId`], and a
    /// concurrent log reversion can clear the inflight to `None` (see
    /// [`Updater::update_conflicting`]) while acks queued before the reset are still arriving. The
    /// caller must not advance `matching` when this returns `false`: the follower state such an ack
    /// reports no longer holds.
    ///
    /// [`Updater::update_conflicting`]: crate::ports::openraft::progress::entry::update::Updater::update_conflicting
    pub(crate) fn ack(&mut self, upto: Option<LogIdOf>, from_inflight_id: InflightId) -> bool {
        match self {
            Inflight::None => false,
            Inflight::Probe {
                log_id_range,
                inflight_id,
            } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                // [O3, K5] host contract: a payload acknowledgement reports a position within the request's range
                crate::ports::openraft::shims::verus_glue::debug_assert_host!(upto >= log_id_range.prev);
                crate::ports::openraft::shims::verus_glue::debug_assert_host!(upto <= log_id_range.last);

                if upto >= log_id_range.prev {
                    *self = Inflight::None;
                }
                true
            }
            Inflight::Snapshot { inflight_id } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                *self = Inflight::None;
                true
            }
            Inflight::LogsSince { prev, inflight_id } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                // [O3, K5] host contract: a pipelined acknowledgement does not go backwards
                crate::ports::openraft::shims::verus_glue::debug_assert_host!(&upto >= prev);

                *prev = upto;
                true
            }
        }
    }

    /// Update inflight state when a conflicting log id is responded by a follower/learner.
    ///
    /// Returns `true` if the conflict matched the current inflight request and was applied;
    /// `false` if it was stale and ignored.
    pub(crate) fn conflict(&mut self, _conflict: u64, from_inflight_id: InflightId) -> bool {
        match self {
            Inflight::None => false,
            Inflight::Probe {
                log_id_range: _,
                inflight_id,
            } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                *self = Inflight::None;
                true
            }
            Inflight::Snapshot { inflight_id } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                // [O3, K5] host contract: a snapshot request draws no conflict reply
                crate::ports::openraft::shims::verus_glue::unreachable_host!("sending snapshot should not conflict");
            }
            Inflight::LogsSince { prev: _, inflight_id } => {
                if *inflight_id != from_inflight_id {
                    return false;
                }

                *self = Inflight::None;
                true
            }
        }
    }
}

} // verus!
