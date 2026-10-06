//! Port of openraft `openraft/src/log_id_range.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::error::Error;
use std::fmt::Display;
use std::fmt::Formatter;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::validit::Validate;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

// TODO: I need just a range, but not a log id range.

/// A log id range of continuous series of log entries.
///
/// The range of log to send is left open right close: `(prev, last]`.
#[derive(Clone, Debug)]
#[derive(PartialEq, Eq)]
pub(crate) struct LogIdRange
{
    /// The prev log id before the first to send, exclusive.
    pub(crate) prev: Option<LogIdOf>,

    /// The last log id to send, inclusive.
    pub(crate) last: Option<LogIdOf>,
}

impl Copy for LogIdRange
where
    LogIdOf: Copy,
{
}

#[verifier::external]
impl Display for LogIdRange
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "({}, {}]", self.prev.display(), self.last.display())
    }
}

#[verifier::external]
impl Validate for LogIdRange
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        crate::ports::openraft::shims::validit::less_equal!(&self.prev, &self.last);
        Ok(())
    }
}

impl LogIdRange
{
    pub(crate) fn new(prev: Option<LogIdOf>, last: Option<LogIdOf>) -> Self {
        Self { prev, last }
    }
}

#[cfg(test)]
mod tests {

    use crate::ports::openraft::engine::testing::UTConfig;
    use crate::ports::openraft::log_id_range::LogIdRange;
    use crate::ports::openraft::type_config::alias::LogIdOf;

    fn log_id(index: u64) -> LogIdOf<UTConfig> {
        crate::ports::openraft::engine::testing::log_id(1, 1, index)
    }

    #[test]
    fn test_log_id_range_validate() -> anyhow::Result<()> {
        let res = std::panic::catch_unwind(|| {
            let r = (LogIdRange::<UTConfig>::new(Some(log_id(5)), None));
            let _x = &r.last;
        });
        crate::ports::openraft::shims::tracing::info!("res: {:?}", res);
        crate::ports::openraft::shims::verus_glue::assert!(res.is_err(), "prev(5) > last(None)");

        let res = std::panic::catch_unwind(|| {
            let r = (LogIdRange::<UTConfig>::new(Some(log_id(5)), Some(log_id(4))));
            let _x = &r.last;
        });
        crate::ports::openraft::shims::tracing::info!("res: {:?}", res);
        crate::ports::openraft::shims::verus_glue::assert!(res.is_err(), "prev(5) > last(4)");

        Ok(())
    }
}

} // verus!
