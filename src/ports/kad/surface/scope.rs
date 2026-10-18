//! [A17 2026-10-18] The scope of the kad node port's theorem: what the host promises about the events it hands
//! the behaviour. Until A17 these were stated as unconditional axioms (`axiom_confirmed_server(c, source)
//! ensures c.servers.contains(..)` for every `c`; `axiom_dial_condition(error)` for every `error`), which are
//! false as stated: an environment assumption is a hypothesis about the values the environment produces, and
//! it belongs where they enter, in the entry point's premise (as Mako's `coupled(ev)`). The trait methods
//! (`NetworkBehaviour`, outside `verus!`) call the `_k3` bodies, whose `requires` carry these; the shell is
//! the host's promise (KG2, KG27; `docs/ghost-log/libp2p/coupling.md` §6). Spec functions only. The index:
//! `docs/ghost-log/libp2p/audit-surface.md`.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::protocol::Kademlia::types as spec;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::shims::libp2p_core::ConnectedPoint;
use crate::ports::kad::shims::libp2p_swarm::{FromSwarm, DialFailure, DialError, dial_opts};
use crate::ports::kad::handler::HandlerEvent;
use crate::ports::kad::surface::views::peer_rank;
use crate::ports::kad::record::store::RecordStore;
use crate::ports::kad::behaviour::Behaviour;

verus! {

impl<TStore: RecordStore> Behaviour<TStore> {
    /// [KG27] The host's premise of a handler event: a peer that confirms the protocol on a connection this node
    /// dialed runs in server mode (the model's servers). [fix, KAD-17] The handler confirms only on a dialed
    /// connection whose remote negotiated the protocol as a server.
    pub(crate) open spec fn event_premise(&self, source: PeerId, event: &HandlerEvent) -> bool {
        match *event {
            HandlerEvent::ProtocolConfirmed { ref endpoint } => match *endpoint {
                ConnectedPoint::Dialer { .. } => self.gcfg@.servers.contains(peer_rank(source)),
                ConnectedPoint::Listener { .. } => true,
            },
            _ => true,
        }
    }
}

/// [KG2] The host's premise of a dial failure: the swarm reports `DialPeerConditionFalse` only with the condition
/// of a dial it refused, and the behaviour dials with the default condition (`DisconnectedAndNotDialing`), never
/// `Always`; the arm upstream marks `unreachable!` is unreachable under it.
pub(crate) open spec fn dial_premise(ev: &DialFailure) -> bool {
    !(*ev.error matches DialError::DialPeerConditionFalse(dial_opts::PeerCondition::Always))
}

/// [KG2] The host's premise of a swarm event (`on_swarm_event`): `dial_premise` for a dial failure, nothing else.
pub(crate) open spec fn swarm_premise(event: &FromSwarm) -> bool {
    match *event {
        FromSwarm::DialFailure(ref df) => dial_premise(df),
        _ => true,
    }
}

} // verus!
