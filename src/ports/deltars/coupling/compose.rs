//! [DL2 step 3c] A writer's run as it is read at its return (docs/ghost-log/delta-rs/coupling.md §4): its put
//! record (every put carries the guarantee `lands`; at most the last can land; after a conflict verdict none can)
//! and its report. `into_future_body` ensures `writer_ok`.
//!
//! [DL7, 2026-11-17] The composition that stood here (`theorem_store`, under the closed world `world_ok`) is
//! removed: the case's end-to-end theorem is `dist_bridge.rs::theorem_exec_delta`, where the writers' ghost logs
//! and the store's are composed by the library into a behavior of the distributed spec, the store is one certified
//! node, and the network's premises are P1 to P3. Its argument (owners distinct, the rely by induction over
//! versions, the reports) is the distributed invariant's (`protocol/Delta/dist_compose.rs`).
use crate::ports::deltars::coupling::landing::*;
use crate::ports::deltars::coupling::store::{mine_at, StoreView};
use crate::protocol::Delta::model;
use vstd::prelude::*;

verus! {

/// One writer's run, read at its return.
pub struct WriterRun {
    pub me: int,
    /// Its fixed inputs (`PreparedCommit::txn_in` of the history it started from).
    pub k: TxnIn,
    /// Its view of the store when `into_future_body` returned.
    pub sv: StoreView,
    /// What it told its application: `Committed(v)`, `Conflict` (a definitive error) or `Unknown`.
    pub report: model::Outcome,
}

/// `into_future_body`'s postcondition, as the composition reads it.
pub open spec fn writer_ok(w: WriterRun) -> bool {
    &&& w.sv.me@ == w.me
    &&& puts_ok(w.k, w.sv)
    &&& forall|i: int| #![trigger w.sv.puts@@[i]] 0 <= i < w.sv.puts@@.len() - 1 ==> put_lost(w.sv, i)
    &&& match w.report {
        model::Outcome::Committed(v) => w.sv.puts@@.len() > 0 && w.sv.puts@@.last().0.len() == v && mine_at(w.sv.h@@, w.me, v),
        model::Outcome::Conflict => puts_lost(w.sv),
        model::Outcome::Unknown => true,
    }
}

} // verus!
