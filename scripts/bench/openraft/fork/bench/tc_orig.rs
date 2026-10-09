//! [O6 bench] The port's type configuration (src/ports/openraft/type_config_impl.rs) spelled over openraft's
//! own types, for the original build. The fork build uses the port's `C` itself.
use openraft::EmptyNode;
use openraft::EntryPayload;
use openraft::OptionalSend;
use openraft::RaftTypeConfig;

#[derive(Debug, Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
pub struct C;

impl RaftTypeConfig for C {
    type D = u64;
    type R = ();
    type NodeId = u64;
    type Node = EmptyNode;
    type Term = u64;
    type LeaderId = openraft::impls::leader_id_adv::LeaderId<u64, u64>;
    type Vote = openraft::impls::Vote<Self::LeaderId>;
    type Payload = EntryPayload<u64, u64, EmptyNode>;
    type Entry = openraft::alias::DefaultEntryOf<Self>;
    type AsyncRuntime = openraft::impls::TokioRuntime;
    type Responder<T>
        = openraft::impls::OneshotResponder<Self, T>
    where T: OptionalSend + 'static;
    type Batch<T>
        = Vec<T>
    where T: OptionalSend + 'static;
    type ErrorSource = openraft::AnyError;
}
