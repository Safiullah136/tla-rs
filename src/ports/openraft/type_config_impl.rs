//! [O2, T4] The one type configuration of the first cut (roadmap §3): adv leader
//! ids over u64 terms and node ids, unit nodes, u64 payloads, no response, `Vec`
//! batches, the oneshot responder, the host runtime of `shims/host_runtime.rs`.
//! Every seeded openraft file is monomorphized to it by the seed script (T4): the
//! original's generic parameter `C` is this type.

use crate::ports::openraft::entry::Entry;
use crate::ports::openraft::entry::EntryPayload;
use crate::ports::openraft::node::EmptyNode;
use crate::ports::openraft::raft::responder::OneshotResponder;
use crate::ports::openraft::shims::anyerror::AnyError;
use crate::ports::openraft::shims::host_runtime::HostRuntime;
use crate::ports::openraft::type_config::RaftTypeConfig;
use crate::ports::openraft::vote::leader_id_adv;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::Vote;
use crate::ports::openraft::OptionalSend;

#[derive(Debug, Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
pub struct C;

impl RaftTypeConfig for C {
    type D = u64;
    type R = ();
    type NodeId = u64;
    type Node = EmptyNode; // `()` has no `Clone` Verus knows; the empty node is a plain struct
    type Term = u64;
    type LeaderId = leader_id_adv::LeaderId<u64, u64>;
    type Vote = Vote<Self::LeaderId>;
    type Payload = EntryPayload<u64, u64, EmptyNode>;
    type Entry = Entry<<Self::LeaderId as RaftLeaderId>::Committed, Self::Payload>;
    type AsyncRuntime = HostRuntime;
    type Responder<T>
        = OneshotResponder<T>
    where T: OptionalSend + 'static;
    type Batch<T>
        = Vec<T>
    where T: OptionalSend + 'static;
    type ErrorSource = AnyError;
}
