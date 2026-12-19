//! Port of smoltcp `src/socket/tcp/congestion/no_control.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

use super::Controller;
use vstd::prelude::*;

// [port, N2] inside `verus!`.
verus! {

#[derive(Debug)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct NoControl;

impl Controller for NoControl {
    open spec fn inv(&self) -> bool { true } // [N2]

    fn window(&self) -> usize {
        usize::MAX
    }
}

} // verus!
