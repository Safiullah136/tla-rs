# [O2 step 3] Spec stubs appended to region files (before the closing `} // verus!`): vstd's contracts on
# `From`, `PartialEq`, `PartialOrd`, `Ord` and `Iterator` impls are guarded by `obeys_*` spec functions of
# the extension traits; a hand-written impl inside `verus!` must implement the extension. Here each one
# says `obeys = false` (sound: the exec result is unconstrained in proofs); O4 gives the real
# specifications where the proofs read these comparisons. Keyed like the other tables.

LABEL = "comparison/conversion spec stub (obeys = false; O4 gives the real spec)"

def from_stub(generics, where, src, dst):
    return f"""
// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl{generics} vstd::std_specs::convert::FromSpecImpl<{src}> for {dst}
{where}{{
    open spec fn obeys_from_spec() -> bool {{ false }}
    open spec fn from_spec(v: {src}) -> Self {{ arbitrary() }}
}}
"""

def eq_stub(generics, where, rhs, ty):
    return f"""
// [O2] equality spec deferred (O4): `obeys_eq_spec` is false, the exec result unconstrained in proofs
impl{generics} vstd::std_specs::cmp::PartialEqSpecImpl<{rhs}> for {ty}
{where}{{
    open spec fn obeys_eq_spec() -> bool {{ false }}
    open spec fn eq_spec(&self, other: &{rhs}) -> bool {{ arbitrary() }}
}}
"""

def pord_stub(generics, where, rhs, ty):
    return f"""
// [O2] order spec deferred (O4): `obeys_partial_cmp_spec` is false, the exec result unconstrained in proofs
impl{generics} vstd::std_specs::cmp::PartialOrdSpecImpl<{rhs}> for {ty}
{where}{{
    open spec fn obeys_partial_cmp_spec() -> bool {{ false }}
    open spec fn partial_cmp_spec(&self, other: &{rhs}) -> Option<Ordering> {{ arbitrary() }}
}}
"""

def ord_stub(generics, where, ty):
    return f"""
// [O2] order spec deferred (O4): `obeys_cmp_spec` is false, the exec result unconstrained in proofs
impl{generics} vstd::std_specs::cmp::OrdSpecImpl for {ty}
{where}{{
    open spec fn obeys_cmp_spec() -> bool {{ false }}
    open spec fn cmp_spec(&self, other: &Self) -> Ordering {{ arbitrary() }}
}}
"""

def iter_stub(generics, where, ty, item, double_ended):
    s = f"""
// [O2] iterator spec deferred: `obeys_prophetic_iter_laws` is false (the iterator is driven by hand, not by
// a `for` loop)
impl{generics} vstd::std_specs::iter::IteratorSpecImpl for {ty}
{where}{{
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {{ false }}
    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<{item}> {{ Seq::empty() }}
    #[verifier::prophetic]
    open spec fn will_return_none(&self) -> bool {{ false }}
    open spec fn decrease(&self) -> Option<nat> {{ None }}
    open spec fn peek(&self, index: int) -> Option<{item}> {{ None }}
}}
"""
    if double_ended:
        s += f"""
impl{generics} vstd::std_specs::iter::DoubleEndedIteratorSpecImpl for {ty}
{where}{{
    open spec fn peek_back(&self, index: int) -> Option<{item}> {{ None }}
}}
"""
    return s

W_LID = "where LID: RaftLeaderId\n"
W_TN = "where\n    Term: RaftTerm,\n    NID: NodeId,\n"
W_NID = "where NID: NodeId\n"
ENTRY = "<C as crate::ports::openraft::RaftTypeConfig>::Entry"

SPEC_STUBS = {
    ("openraft", "engine/command.rs"):
        from_stub("", "", "sm::Command", "Command")
        + eq_stub("", f"where\n    {ENTRY}: PartialEq,\n    BatchOf<{ENTRY}>: PartialEq,\n", "Command", "Command")
        + eq_stub("<T>", "where\n    T: Debug + PartialEq + Eq + OptionalSend,\n", "ValueSender<T>", "ValueSender<T>")
        + from_stub("", "", "ValueSender<VoteResponse>", "Respond")
        + from_stub("", "", "ValueSender<SnapshotResponse>", "Respond")
        + from_stub("", "", "ValueSender<Result<(), InitializeError>>", "Respond"),
    ("openraft", "raft_state/io_state/io_id.rs"): pord_stub("", "", "IOId", "IOId"),
    ("openraft", "vote/vote.rs"): pord_stub("<LID>", W_LID, "Vote<LID>", "Vote<LID>"),
    ("openraft", "vote/committed.rs"): ord_stub("<LID>", W_LID, "CommittedVote<LID>"),
    ("openraft", "vote/ref_vote.rs"): pord_stub("<'a, LID>", W_LID, "RefVote<'a, LID>", "RefVote<'a, LID>"),
    ("openraft", "vote/leader_id/leader_id_std.rs"):
        pord_stub("<Term, NID>", W_TN, "LeaderId<Term, NID>", "LeaderId<Term, NID>")
        + eq_stub("<Term, NID>", W_TN, "CommittedLeaderId<Term>", "LeaderId<Term, NID>")
        + pord_stub("<Term, NID>", W_TN, "CommittedLeaderId<Term>", "LeaderId<Term, NID>")
        + eq_stub("<Term, NID>", W_TN, "LeaderId<Term, NID>", "CommittedLeaderId<Term>")
        + pord_stub("<Term, NID>", W_TN, "LeaderId<Term, NID>", "CommittedLeaderId<Term>")
        + from_stub("", "", "u64", "CommittedLeaderId<u64>"),
    ("openraft", "entry/entry.rs"):
        eq_stub("<CLID, P>", "where\n    CLID: RaftCommittedLeaderId,\n    P: RaftPayload + PartialEq,\n", "Entry<CLID, P>", "Entry<CLID, P>"),
    ("openraft", "membership/membership.rs"):
        from_stub("<NID, N>", "where\n    NID: NodeId,\n    N: Node,\n", "BTreeMap<NID, N>", "Membership<NID, N>"),
    ("openraft", "errors/membership_error.rs"):
        from_stub("<CLID, NID>", "where\n    CLID: RaftCommittedLeaderId,\n    NID: NodeId,\n", "MembershipError<NID>", "ChangeMembershipError<CLID, NID>")
        + from_stub("<NID>", W_NID, "EmptyMembership", "MembershipError<NID>")
        + from_stub("<NID>", W_NID, "NodeNotFound<NID>", "MembershipError<NID>"),
    ("openraft", "errors/linearizable_read_error.rs"):
        from_stub("", "", "ForwardToLeader", "LinearizableReadError") + from_stub("", "", "QuorumNotEnough", "LinearizableReadError"),
    ("openraft", "errors/fatal.rs"): from_stub("", "", "StorageError", "Fatal"),
    ("openraft", "errors/reject_append_entries.rs"):
        from_stub("", "", "RejectVote", "RejectAppendEntries") + from_stub("", "", "RejectAppendEntries", "StreamAppendError"),
    ("openraft", "engine/leader_log_ids_iter.rs"):
        iter_stub("<CLID>", "where CLID: RaftCommittedLeaderId\n", "LeaderLogIdsIter<CLID>", "LogId<CLID>", True),
    ("openraft", "engine/pending_responds.rs"):
        iter_stub("<'a>", "", "DrainSatisfied<'a>", "(DrainPhase, Respond)", False),
}

# The hand-written errors/mod.rs slice gets the same stubs by hand (scripts do not touch it); listed here
# so the ledger counts them: ClientWriteError (3), InitializeError (2).
ERRORS_MOD_STUBS = (
    from_stub("", "", "ForwardToLeader", "ClientWriteError")
    + from_stub("", "", "ChangeMembershipError<CommittedLeaderIdOf, <C as crate::ports::openraft::RaftTypeConfig>::NodeId>", "ClientWriteError")
    + from_stub("", "", "PreconditionFailed", "ClientWriteError")
    + from_stub("", "", "NotAllowed", "InitializeError")
    + from_stub("", "", "NotInMembers", "InitializeError")
)
