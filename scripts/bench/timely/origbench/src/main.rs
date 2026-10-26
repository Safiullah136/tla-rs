// Original-side root: timely-dataflow (pinned checkout, third_party/timely.lock)
// + the shared body. Only `prelude` differs from scripts/bench/timely/vbench.rs.
#![allow(dead_code, unused_imports)]
mod prelude {
    pub use timely::progress::{ChangeBatch, Antichain, Timestamp, PathSummary, Location, Port, Source, Target};
    pub use timely::progress::frontier::{MutableAntichain, AntichainRef};
    pub use timely::progress::operate::{Operate, Connectivity, PortConnectivity, PortConnectivityBuilder, SharedProgress, FrontierInterest};
    pub use timely::progress::reachability::{Builder, Tracker};
    pub use timely::progress::{Subgraph, SubgraphBuilder};
    pub use timely::progress::timestamp::Refines;
    /// the root scope's timestamp (`()` in timely; the port's `Root` unit struct, T15)
    pub type RootT = ();
    pub const ROOT: RootT = ();
    pub use timely::order::{PartialOrder, Product};
    pub use timely::scheduling::{Schedule, Activations};
    pub use timely::worker::Worker;
    /// A single-threaded worker (the `Thread` allocator) in the given progress mode.
    pub fn worker(eager: bool) -> Worker {
        let mode = if eager { timely::worker::ProgressMode::Eager } else { timely::worker::ProgressMode::Demand };
        let cfg = timely::WorkerConfig::default().progress_mode(mode);
        let alloc = timely::communication::Allocator::Thread(timely::communication::allocator::thread::Thread::default());
        Worker::new(cfg, alloc, None)
    }
}
#[path = "../../bench_common.rs"]
mod bench_common;
#[path = "../../diff_common.rs"]
mod diff_common;
fn main() {
    if std::env::var("BENCH_MODE").map(|m| m == "diff").unwrap_or(false) { diff_common::main() } else { bench_common::main() }
}
