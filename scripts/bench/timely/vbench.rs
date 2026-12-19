// Port-side root: src/ports/timely (the Verus port) + the shared body.
// Built with `verus --compile --no-verify -C opt-level=3` so the port is
// compiled by the same toolchain that will verify it.
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports; // -> ports/mod.rs -> src/ports/timely
mod protocol; // -> protocol/mod.rs -> src/protocol/Timely (the spec the abstraction refers to)
mod prelude {
    pub use crate::ports::timely::progress::{ChangeBatch, Antichain, Timestamp, PathSummary, Location, Port, Source, Target};
    pub use crate::ports::timely::progress::frontier::{MutableAntichain, AntichainRef};
    pub use crate::ports::timely::progress::operate::{Operate, Connectivity, PortConnectivity, PortConnectivityBuilder, SharedProgress, FrontierInterest};
    pub use crate::ports::timely::progress::reachability::{Builder, Tracker};
    pub use crate::ports::timely::progress::{Subgraph, SubgraphBuilder};
    pub use crate::ports::timely::progress::timestamp::Refines;
    /// the root scope's timestamp (`()` in timely; the port's `Root` unit struct, T15)
    pub type RootT = crate::ports::timely::progress::timestamp::Root;
    pub const ROOT: RootT = crate::ports::timely::progress::timestamp::Root;
    pub use crate::ports::timely::order::{PartialOrder, Product};
    pub use crate::ports::timely::shims::scheduling::{Schedule, Activations};
    pub use crate::ports::timely::shims::worker::{Worker, ProgressMode};
    /// The shim worker: index 0 of 1, loopback progress channel, logging off.
    pub fn worker(eager: bool) -> Worker {
        Worker::single(if eager { ProgressMode::Eager } else { ProgressMode::Demand })
    }
}
#[path = "bench_common.rs"]
mod bench_common;
#[path = "diff_common.rs"]
mod diff_common;
fn main() {
    if std::env::var("BENCH_MODE").map(|m| m == "diff").unwrap_or(false) { diff_common::main() } else { bench_common::main() }
}
