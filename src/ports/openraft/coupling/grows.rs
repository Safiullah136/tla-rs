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
    assert forall|q: int| a.glog().len() <= q < c.glog().len() && (#[trigger] c.glog()[q]) is Recv implies false by {
        if q < b.glog().len() { assert(c.glog()[q] == b.glog()[q]); }
    }
}

/// [A20-7] A step handed nothing was handed messages of any set.
pub proof fn lemma_log_grows_is_in(a: RaftState, b: RaftState, allowed: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires RaftState::log_grows(&a, &b),
    ensures RaftState::log_grows_in(&a, &b, allowed),
{
}

/// [A20-7] The growth of steps that were handed messages composes.
pub proof fn lemma_log_grows_in_trans(a: RaftState, b: RaftState, c: RaftState, allowed: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires RaftState::log_grows_in(&a, &b, allowed), RaftState::log_grows_in(&b, &c, allowed),
    ensures RaftState::log_grows_in(&a, &c, allowed),
{
    lemma_prefix_trans(a.gcert(), b.gcert(), c.gcert());
    lemma_prefix_trans(a.glog(), b.glog(), c.glog());
    assert forall|q: int| a.glog().len() <= q < c.glog().len() && (#[trigger] c.glog()[q]) is Recv implies allowed.contains((c.glog()[q]->Recv_0, c.glog()[q]->Recv_1)) by {
        if q < b.glog().len() { assert(c.glog()[q] == b.glog()[q]); }
    }
}

/// [A20-7] A larger set of readings.
pub proof fn lemma_log_grows_in_widen(a: RaftState, b: RaftState, s1: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>, s2: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires RaftState::log_grows_in(&a, &b, s1), s1.subset_of(s2),
    ensures RaftState::log_grows_in(&a, &b, s2),
{
}

/// [A20-7] A step handed messages between steps handed nothing.
pub proof fn lemma_log_grows_mid(a: RaftState, b: RaftState, c: RaftState, d: RaftState, allowed: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires RaftState::log_grows(&a, &b), RaftState::log_grows_in(&b, &c, allowed), RaftState::log_grows(&c, &d),
    ensures RaftState::log_grows_in(&a, &d, allowed),
{
    lemma_log_grows_is_in(a, b, allowed);
    lemma_log_grows_is_in(c, d, allowed);
    lemma_log_grows_in_trans(a, b, c, allowed);
    lemma_log_grows_in_trans(a, c, d, allowed);
}

/// [A20-7] Two steps handed messages, under one set that holds both steps' readings.
pub proof fn lemma_log_grows_in2(a: RaftState, b: RaftState, c: RaftState, s1: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>, s2: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>, s: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires RaftState::log_grows_in(&a, &b, s1), RaftState::log_grows_in(&b, &c, s2), s1.subset_of(s), s2.subset_of(s),
    ensures RaftState::log_grows_in(&a, &c, s),
{
    lemma_log_grows_in_widen(a, b, s1, s);
    lemma_log_grows_in_widen(b, c, s2, s);
    lemma_log_grows_in_trans(a, b, c, s);
}

/// [A20-7] A recording whose opener is the receipt `(src, m)`, or no receipt, reads at most `(src, m)`.
pub proof fn lemma_opener_reads_sub(cond: bool, opener: crate::protocol::RaftOR::ghost_log::Entry, s: Set<(int, crate::protocol::RaftOR::types::LRaftMessage)>)
    requires opener is Recv ==> s.contains((opener->Recv_0, opener->Recv_1)),
    ensures crate::ports::openraft::coupling::segment::opener_reads(cond, opener).subset_of(s),
{
}

pub broadcast group group_log_grows {
    lemma_log_grows_refl,
    lemma_log_grows_trans,
}

} // verus!
