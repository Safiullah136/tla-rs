//! [DL2] Spec views of a commit's actions: the subsequences of each kind, in order, defined over prefixes so that a
//! loop over the actions maintains them one step at a time (`lemma_take_step`).
use crate::ports::deltars::kernel::{Action, Add, Metadata, Protocol, Remove};
use vstd::prelude::*;

verus! {

pub open spec fn removes_of(acts: Seq<Action>) -> Seq<Remove>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else {
        let prev = removes_of(acts.drop_last());
        match acts.last() {
            Action::Remove(r) => prev.push(r),
            _ => prev,
        }
    }
}

pub open spec fn adds_of(acts: Seq<Action>) -> Seq<Add>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else {
        let prev = adds_of(acts.drop_last());
        match acts.last() {
            Action::Add(a) => prev.push(a),
            _ => prev,
        }
    }
}

pub open spec fn metadatas_of(acts: Seq<Action>) -> Seq<Metadata>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else {
        let prev = metadatas_of(acts.drop_last());
        match acts.last() {
            Action::Metadata(m) => prev.push(m),
            _ => prev,
        }
    }
}

pub open spec fn protocols_of(acts: Seq<Action>) -> Seq<Protocol>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else {
        let prev = protocols_of(acts.drop_last());
        match acts.last() {
            Action::Protocol(p) => prev.push(p),
            _ => prev,
        }
    }
}

/// The app ids of the `Txn` actions.
pub open spec fn app_ids_of(acts: Seq<Action>) -> Seq<String>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else {
        let prev = app_ids_of(acts.drop_last());
        match acts.last() {
            Action::Txn(t) => prev.push(t.app_id),
            _ => prev,
        }
    }
}

/// The paths of removes.
pub open spec fn remove_paths(rs: Seq<Remove>) -> Set<String> {
    rs.map_values(|r: Remove| r.path).to_set()
}

/// The paths of removes with `dataChange = true`.
pub open spec fn dc_remove_paths(rs: Seq<Remove>) -> Set<String> {
    rs.filter(|r: Remove| r.data_change).map_values(|r: Remove| r.path).to_set()
}

pub open spec fn add_paths(adds: Seq<Add>) -> Set<String> {
    adds.map_values(|a: Add| a.path).to_set()
}

/// `a` is a Remove of `x` with `dataChange = true`.
pub open spec fn is_dc_remove_of(a: Action, x: String) -> bool {
    a matches Action::Remove(r) && r.data_change && r.path == x
}

/// `a` is a Remove of `x` (any `dataChange`).
pub open spec fn is_remove_of(a: Action, x: String) -> bool {
    a matches Action::Remove(r) && r.path == x
}

/// Some file of `files` has path `x`.
pub open spec fn reads_path(files: Seq<Add>, x: String) -> bool {
    exists|k: int| 0 <= k < files.len() && #[trigger] files[k].path == x
}

/// One step of a loop over `acts`: the prefix of `n + 1` actions is the prefix of `n` and `acts[n]`.
pub proof fn lemma_take_step(acts: Seq<Action>, n: int)
    requires
        0 <= n < acts.len(),
    ensures
        acts.take(n + 1).drop_last() == acts.take(n),
        acts.take(n + 1).last() == acts[n],
        acts.take(n + 1).len() == n + 1,
{
    assert(acts.take(n + 1).drop_last() =~= acts.take(n));
}

} // verus!
