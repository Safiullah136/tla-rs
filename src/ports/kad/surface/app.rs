//! [IOMatch-app 2026-11-01] The application channel of IOMatch: for each entry point the application calls, what the
//! call did as the log records it, in terms of the call's arguments and result (the entry points' `ensures` in
//! `behaviour.rs`). A call that starts a query names the query it started, the next identifier of the log before the
//! call, and its kind, built from the arguments; a call that fails started none; the local calls name the record or
//! the provider record they changed. The state is the log's (`gl::replay`), which `inv` makes the code's view.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::ghost_log as gl;
use crate::ports::kad::query::QueryId;

verus! {

/// The call started query `q`, of kind `kind`: the next query of the log before the call, held in the log after it.
pub open spec fn started(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, q: QueryId, kind: spec::QueryKind) -> bool {
    &&& q.idx() == gl::replay(id, l0).next_query
    &&& gl::replay(id, l1).queries.contains_key(q.idx())
    &&& gl::replay(id, l1).queries[q.idx()].kind == kind
}

/// The call started no query.
pub open spec fn none_started(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>) -> bool {
    gl::replay(id, l1).next_query == gl::replay(id, l0).next_query
}

/// A publication of a record with this key and value (the node gives it its publisher, lifetime and provenance);
/// `to`: to destinations the application chose (`put_record_to`), not to the closest peers (`put_record`).
pub open spec fn put_kind(kind: spec::QueryKind, key: spec::Key, value: spec::Value, to: bool) -> bool {
    kind matches spec::QueryKind::Put { record, targets } && record.key == key && record.value == value && (targets is Some) == to
}

/// The call started query `q`, a publication as `put_kind` says.
pub open spec fn started_put(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, q: QueryId, key: spec::Key,
    value: spec::Value, to: bool) -> bool
{
    &&& q.idx() == gl::replay(id, l0).next_query
    &&& gl::replay(id, l1).queries.contains_key(q.idx())
    &&& put_kind(gl::replay(id, l1).queries[q.idx()].kind, key, value, to)
}

/// The call removed the record under key `k`, or changed nothing. (Which records the node removes, its own only, is
/// the code's choice; the spec's `RemoveLocal` allows any.)
pub open spec fn removed_or_kept(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, k: spec::Key) -> bool {
    let s0 = gl::replay(id, l0);
    l1 == l0 || gl::replay(id, l1) == (crate::protocol::Kademlia::node::Node { store: s0.store.remove(k), ..s0 })
}

/// Peer `p` has no entry in the routing table the log reaches.
pub open spec fn out_of_table(id: spec::PeerId, l: Seq<gl::Entry>, p: spec::PeerId) -> bool {
    !crate::protocol::Kademlia::routing::in_table(gl::replay(id, l), p)
}

/// Peer `p` is the pending candidate of its bucket in the routing table the log reaches.
pub open spec fn pending_in_table(id: spec::PeerId, l: Seq<gl::Entry>, p: spec::PeerId) -> bool {
    let s = gl::replay(id, l);
    crate::protocol::Kademlia::routing::bkt(s, spec::bucket_of(s.id, p)).pending matches Some(pe) && pe.peer == p
}

/// The key a lookup for the application's key `k` targets: the hash of the key's bytes (KG23).
pub open spec fn target_key<K>(k: K) -> spec::Key {
    crate::ports::kad::surface::views::key_of_kb(crate::ports::kad::kbucket::kb_of(crate::ports::kad::kbucket::app_key_bytes(k)))
}

} // verus!
