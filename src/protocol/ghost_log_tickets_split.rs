//! `path_ok` is GroupValid's shape clause and LogLegal together (`ghost_log_tickets.rs`: `shapes_ok`,
//! `legal_path`). The lemma lives in a module of its own so that the ticket modules can use it everywhere
//! (`broadcast use`): a module cannot broadcast a lemma it proves itself.

use vstd::prelude::*;
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_tickets::{CG, path_ok, shapes_ok, legal_path, group_shape_ok};

verus! {

/// `path_ok` is its two halves: every group has the shape, and every group is its action.
pub proof fn lemma_path_ok_split<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, c: P::Consts)
    ensures path_ok::<P>(s, gs, c) == (shapes_ok::<P>(gs) && legal_path::<P>(s, gs, c)),
    decreases gs.len(),
{
    if gs.len() > 0 {
        let d = gs.drop_last();
        lemma_path_ok_split::<P>(s, d, c);
        if shapes_ok::<P>(gs) {
            assert forall|k: int| 0 <= k < d.len() implies group_shape_ok::<P>((#[trigger] d[k]).label, d[k].group) by {
                assert(d[k] == gs[k]);
            }
            assert(group_shape_ok::<P>(gs[gs.len() - 1].label, gs[gs.len() - 1].group));
        }
        if shapes_ok::<P>(d) && group_shape_ok::<P>(gs.last().label, gs.last().group) {
            assert forall|k: int| 0 <= k < gs.len() implies group_shape_ok::<P>((#[trigger] gs[k]).label, gs[k].group) by {
                if k < gs.len() - 1 { assert(gs[k] == d[k]); } else { assert(gs[k] == gs.last()); }
            }
        }
    }
}

/// The same, where a path is spoken of (the form the proofs over `path_ok` use without naming it).
pub broadcast proof fn lemma_path_ok_is<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, c: P::Consts)
    ensures #[trigger] path_ok::<P>(s, gs, c) == (shapes_ok::<P>(gs) && legal_path::<P>(s, gs, c)),
{
    lemma_path_ok_split::<P>(s, gs, c);
}

} // verus!
