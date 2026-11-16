//! [A22, A21] The permission of an open segment and its certification (the send rule: certified, then
//! recorded, then handed out). The operations that used to live here over a `LogNode` (open a group, record a
//! write, a send, a mark, close the group, roll a dangling opener back) are now the operations of the log's
//! handle, `GLog` (`ghost_log_handle.rs`), which require these predicates where a send is recorded and where a
//! segment is closed.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::Entry;
use crate::protocol::ghost_log_core::LogProtocol;
use crate::protocol::ghost_log_local::{LocalInv, seg_state_from, seg_sends, seg_trigger};

verus! {

/// A permission: the action an open segment is to be, the state it ends in, and the messages it sends, in order.
#[verifier::reject_recursive_types(P)]
pub struct Perm<P: LocalInv> {
    pub label: P::Label,
    pub post: P::State,
    pub sends: Seq<P::Msg>,
}

/// The open segment of `log`, a log that starts from `s0`, is certified with `perm`: from the segment's start
/// state, `perm` is its label's action, and the label fits the segment's trigger. It reads the log through the
/// segment's start state and trigger only, which no record inside the segment changes: once certified, certified
/// until the close.
pub open spec fn certified_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts, perm: Perm<P>) -> bool {
    &&& P::action_holds(perm.label, seg_state_from::<P>(s0, log), perm.post, c, perm.sends)
    &&& P::label_compatible(perm.label, seg_trigger::<P>(log))
}

/// The same for a log that starts from the protocol's initial state.
pub open spec fn certified<P: LocalInv>(log: Seq<Entry<P>>, c: P::Consts, perm: Perm<P>) -> bool {
    certified_from::<P>(P::init(), log, c, perm)
}

/// `m` is the next message `perm` permits after the sends recorded so far.
pub open spec fn next_send<P: LocalInv>(log: Seq<Entry<P>>, perm: Perm<P>, m: P::Msg) -> bool {
    &&& seg_sends::<P>(log).len() < perm.sends.len()
    &&& perm.sends.take(seg_sends::<P>(log).len() as int) == seg_sends::<P>(log)
    &&& perm.sends[seg_sends::<P>(log).len() as int] == m
}

} // verus!
