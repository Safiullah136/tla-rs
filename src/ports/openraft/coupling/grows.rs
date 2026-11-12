//! [O11] The step contract's `H ⪯ H'` for openraft (`theory/contract-framework.md` §8.2): `RaftState::log_grows`
//! (`gstate.rs`), chained through the call tree by two broadcast lemmas. Kept in a module of its own: a module that
//! broadcasts them must not be one they read (`gstate.rs`, `segment.rs`, `tickets.rs`).

use vstd::prelude::*;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::segment::{lemma_prefix_refl, lemma_prefix_trans};

verus! {

/// [O11] A step that changes nothing grows the log (the automatic form).
pub broadcast proof fn lemma_log_grows_refl(s: RaftState)
    ensures #[trigger] RaftState::log_grows(&s, &s),
{
    lemma_prefix_refl(s.gcert());
    lemma_prefix_refl(s.glog());
}

/// [O11] Growth composes (the automatic form): what a step's contract chains its callees' growth with.
pub broadcast proof fn lemma_log_grows_trans(a: RaftState, b: RaftState, c: RaftState)
    requires RaftState::log_grows(&a, &b), RaftState::log_grows(&b, &c),
    ensures #![trigger RaftState::log_grows(&a, &b), RaftState::log_grows(&b, &c)] RaftState::log_grows(&a, &c),
{
    lemma_prefix_trans(a.gcert(), b.gcert(), c.gcert());
    lemma_prefix_trans(a.glog(), b.glog(), c.glog());
}

pub broadcast group group_log_grows {
    lemma_log_grows_refl,
    lemma_log_grows_trans,
}

} // verus!
