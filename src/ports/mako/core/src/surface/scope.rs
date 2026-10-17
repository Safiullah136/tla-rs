// [A16 2026-10-17] The scope of Mako's theorem: which calls it covers. `coupled` is the per-event
// premise beyond `admits` (the gate `gated_`, Setup's order on a fresh core, a proposal while
// leading with a value, a reply's role read under the lock, a round end while leading);
// `coupled_checked` is `step_checked`'s, whose admission supplies the messages' sender facts.
// Both are generated from `gate_schema.json` into `scope_gen.rs` and read as `gate.md`; this file
// keeps `settle_inputs_ok`. `admits` itself stays beside the events (`event.rs`). The index:
// `docs/ghost-log/mako/audit-surface.md`.

#[allow(unused_imports)]
use crate::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use glr::protocol::Raft::types::*;
#[allow(unused_imports)]
use glr::protocol::Raft::raft::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log::*;
#[allow(unused_imports)]
use glr::protocol::Raft::membership::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log_compose::cluster_c;
#[allow(unused_imports)]
use super::views::*;
#[allow(unused_imports)]
use super::couple::*;
#[allow(unused_imports)]
use super::bindings::*;

verus! {

// What the shell hands a settlement (the host contract): the configured
// size; replies from other members (the peer each callback was made for,
// F1); a grant at the campaign's term (the reply answers this campaign's
// request, and a voter grants at the request's term).
pub open spec fn settle_inputs_ok<C>(core: &RaftCore<C>, voters: Seq<u16>, granted: Seq<bool>,
                                     terms: Seq<i64>, term: u64, n_total: u64) -> bool {
    &&& n_total as int == core.config_members_@.len()
    &&& forall|k: int| 0 <= k < voters.len()
            ==> core.config_members_@.contains(#[trigger] voters[k]) && voters[k] != core.site_id_
    &&& forall|k: int| 0 <= k < granted.len() && #[trigger] granted[k] ==> terms[k] as int == term as int
}

} // verus!
