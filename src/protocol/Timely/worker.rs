//! [R7 2026-10-16] The worker model: what one worker of the Combined model sees and changes
//! (`LView`: its unsent progress and its propagation state), its five local actions (`LAction`), and
//! the local effect of each (`local_step`), with `local_run` for a sequence of them. Stated over the
//! spec's `Dataflow<T, S>` alone, so that the worker's ghost log (`ghost_log.rs`) and its composition
//! (`ghost_log_compose.rs`) live on the protocol side, as Raft's and Kademlia's do; the port's
//! `refine.rs` re-exports these names and proves that the tracker refines them.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::propagate::PConfig;
use crate::protocol::Timely::combined::{cm_all, propagate_all as spec_propagate_all};
use crate::protocol::Timely::exchange_ext::{Ext, inner_part};
use crate::protocol::Timely::graph::Dataflow;

verus! {

/// What one worker sees and changes of a Combined configuration: its unsent progress (`temp`)
/// and its propagation state (`prop`, with the pointstamp changes received but not yet applied
/// folded in, since the spec's RecvUpd applies them at once).
#[verifier::reject_recursive_types(T)]
pub struct LView<T> {
    pub temp: ZMset<(int, T)>,
    pub prop: PConfig<T>,
}

/// A worker's local action, as the ghost log records it: the spec's four worker actions.
/// `PerformOp` carries the change a child reported (its legality is the operator contract,
/// G5, checked at composition); `SendUpd` the message broadcast; `RecvUpd` the message
/// received with its sender and sequence number; `Propagate` has no data.
#[verifier::reject_recursive_types(T)]
pub enum LAction<T> {
    PerformOp { child: int, delta: ZMset<(int, T)> },
    SendUpd { msg: ZMset<(int, T)> },
    RecvUpd { from: int, seq: int, msg: ZMset<(int, T)> },
    Propagate,
    /// [D7] The parent's frontier accepted at the scope's inputs (`accept_frontier`): the change
    /// `d` at child 0's sources, applied to the worker's pointstamps as a received message is.
    Accept { d: ZMset<(int, T)> },
}

/// The local effect of each action (the spec's action restricted to the worker's components).
/// [D7] A received message is applied in its inner part; the external part is the scope's
/// report to its parent.
pub open spec fn local_step<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, v0: LView<T>, a: LAction<T>, v1: LView<T>) -> bool {
    match a {
        LAction::PerformOp { child, delta } => v1 == (LView { temp: v0.temp.add(delta), prop: v0.prop }),
        LAction::SendUpd { msg } => msg == v0.temp && v1 == (LView { temp: ZMset::<(int, T)>::empty(), prop: v0.prop }),
        LAction::RecvUpd { from, seq, msg } => v1 == (LView { temp: v0.temp, prop: cm_all(g, v0.prop, inner_part(e, msg)) }),
        LAction::Propagate => v1.temp == v0.temp && spec_propagate_all(g, v0.prop, v1.prop),
        LAction::Accept { d } => v1 == (LView { temp: v0.temp, prop: cm_all(g, v0.prop, d) }),
    }
}

/// `views` are the states along `log`.
pub open spec fn local_run<T, S>(g: Dataflow<T, S>, e: Ext<(int, T)>, views: Seq<LView<T>>, log: Seq<LAction<T>>) -> bool {
    &&& views.len() == log.len() + 1
    &&& forall|i: int| 0 <= i < log.len() ==> local_step(g, e, views[i], #[trigger] log[i], views[i + 1])
}

/// The propagation configuration with nothing tracked (a fresh tracker's: G11).
pub open spec fn init_pconfig<T, S>(g: Dataflow<T, S>) -> PConfig<T> {
    PConfig {
        nl: g.nl,
        pts: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
        imp: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
        work: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
    }
}

} // verus!
