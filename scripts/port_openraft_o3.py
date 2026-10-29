# [O3] Panic-freedom and the structural invariants (roadmap §4, O3). Step 0: the orders. Every comparison of
# votes, leader ids and log ids goes through `PartialOrd`; Verus knows a hand-written or derived order only
# through a `PartialOrdSpecImpl`. O2 left them as stubs (`obeys = false`: the exec result unconstrained);
# here they become real: the derived orders are lexicographic over the fields (std's `derive`, trusted),
# the hand-written ones (`RefVote`, `Vote`, `IOId`) are verified against their specification. The vote
# traits gain the spec functions the specifications read. Exact-text entries (old, new, label[, count]).
G = "crate::ports::openraft::shims::verus_glue::"
RLI = "crate::ports::openraft::vote::RaftLeaderId::"
PS = "vstd::std_specs::cmp::PartialOrdSpec"
L_BROW = "O3 boundary row (a protocol fact trusted at the site until O4's coupling discharges it)"
L_SPEC = "O3 contract (spec fn / requires / ensures: a pure addition)"
L_TRUST = "O3 trusted residue (external_body with the reason)"
L_HOST = "O3 host contract check (K-row: the original's run-time check, assumed here)"
L_T3 = "T3 (equivalent rewrite for the O3 proofs: closure/Option form)"
PES = "vstd::std_specs::cmp::PartialEqSpec"
def derived_peq(generics, where, ty, body, obeys):
    return f"""
// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
impl{generics} vstd::std_specs::cmp::PartialEqSpecImpl<{ty}> for {ty}
{where}{{
    open spec fn obeys_eq_spec() -> bool {{ {obeys} }}
    open spec fn eq_spec(&self, other: &{ty}) -> bool {{
        {body}
    }}
}}
"""
def peq(ty, a, b): return f"<{ty} as {PES}>::eq_spec({a}, {b})"
def obeys_e(*tys): return " && ".join(f"<{ty} as {PES}>::obeys_eq_spec()" for ty in tys)
L_T16 = "T16 (Copy: the leader-id traits require it; a derived Clone written out as the copy it is, with its specification)"

O3 = {
    ("openraft", "vote/raft_vote.rs"): [
        ("    fn to_owned_vote(&self) -> Vote<Self::LeaderId> {\n        Vote::from_leader_id(self.leader_id().clone(), self.is_committed())\n",
         "    fn to_owned_vote(&self) -> (r: Vote<Self::LeaderId>)\n        ensures r.leader_id == self.leader_id_spec(), r.committed == self.committed_spec(),\n    {\n        Vote::from_leader_id(*self.leader_id(), self.is_committed())\n", L_T3),
        ("    fn to_leader_node_id(&self) -> LeaderNodeId<Self::LeaderId> {\n        self.leader_node_id().clone()\n",
         "    fn to_leader_node_id(&self) -> (r: LeaderNodeId<Self::LeaderId>)\n        ensures r == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.leader_id_spec()),\n    {\n        *self.leader_node_id()\n", L_T3),
        ("    fn leader_node_id(&self) -> &LeaderNodeId<Self::LeaderId> {\n", "    fn leader_node_id(&self) -> (r: &LeaderNodeId<Self::LeaderId>)\n        ensures *r == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.leader_id_spec()),\n    {\n", L_SPEC),
        ("    fn to_leader_id(&self) -> Self::LeaderId {\n        self.leader_id().clone()\n", "    fn to_leader_id(&self) -> (r: Self::LeaderId)\n        ensures r == self.leader_id_spec(),\n    {\n        *self.leader_id()\n", L_T3),
        ("    fn to_committed(&self) -> CommittedVote<Self::LeaderId> {\n", "    fn to_committed(&self) -> (r: CommittedVote<Self::LeaderId>)\n        ensures r.leader_id == self.leader_id_spec(),\n    {\n", L_SPEC),
        ("    fn to_non_committed(&self) -> UncommittedVote<Self::LeaderId> {\n", "    fn to_non_committed(&self) -> (r: UncommittedVote<Self::LeaderId>)\n        ensures r.leader_id == self.leader_id_spec(),\n    {\n", L_SPEC),
        ("    fn from_leader_id(leader_id: Self::LeaderId, committed: bool) -> Self;\n",
         "    /// [O3] The vote's parts, in specifications: what `leader_id()` and `is_committed()` return;\n"
         "    /// `constructible`: whether `from_leader_id` is available (not for `CommittedVote`, which aborts).\n"
         "    spec fn constructible() -> bool;\n\n"
         "    spec fn leader_id_spec(&self) -> Self::LeaderId;\n\n"
         "    spec fn committed_spec(&self) -> bool;\n\n"
         "    fn from_leader_id(leader_id: Self::LeaderId, committed: bool) -> (r: Self)\n"
         "        requires Self::constructible(),\n"
         "        ensures r.leader_id_spec() == leader_id, r.committed_spec() == committed;\n", L_SPEC),
        ("    fn term(&self) -> LeaderTerm<Self::LeaderId> {\n        self.leader_id().term()\n", "    fn term(&self) -> (r: LeaderTerm<Self::LeaderId>)\n        ensures r == " + RLI + "term_spec(&self.leader_id_spec()),\n    {\n        self.leader_id().term()\n", L_SPEC),
        ("    fn new_with_default_term(node_id: LeaderNodeId<Self::LeaderId>) -> Self {\n",
         "    fn new_with_default_term(node_id: LeaderNodeId<Self::LeaderId>) -> Self\n        requires Self::constructible(),\n    {\n", L_SPEC),
        ("    fn from_term_node_id(term: LeaderTerm<Self::LeaderId>, node_id: LeaderNodeId<Self::LeaderId>) -> Self {\n",
         "    fn from_term_node_id(term: LeaderTerm<Self::LeaderId>, node_id: LeaderNodeId<Self::LeaderId>) -> Self\n        requires Self::constructible(),\n    {\n", L_SPEC),
        ("        committed: bool,\n    ) -> Self {\n        let leader_id = Self::LeaderId::new(term, node_id);\n",
         "        committed: bool,\n    ) -> Self\n        requires Self::constructible(),\n    {\n        let leader_id = Self::LeaderId::new(term, node_id);\n", L_SPEC),
        ("    fn leader_id(&self) -> &Self::LeaderId;\n",
         "    fn leader_id(&self) -> (r: &Self::LeaderId)\n        ensures *r == self.leader_id_spec();\n", L_SPEC),
        ("    fn is_committed(&self) -> bool;\n",
         "    fn is_committed(&self) -> (r: bool)\n        ensures r == self.committed_spec();\n", L_SPEC),
        ("    fn as_ref_vote(&self) -> RefVote<'_, Self::LeaderId> {\n",
         "    fn as_ref_vote(&self) -> (r: RefVote<'_, Self::LeaderId>)\n"
         "        ensures *r.leader_id == self.leader_id_spec(), r.committed == self.committed_spec(),\n    {\n", L_SPEC),
    ],
    ("openraft", "vote/vote.rs"): [
        ("    pub fn is_committed(&self) -> bool {\n        self.committed\n", "    pub fn is_committed(&self) -> (r: bool)\n        ensures r == self.committed,\n    {\n        self.committed\n", L_SPEC),
        ("    pub fn leader_id(&self) -> &LID {\n        &self.leader_id\n", "    pub fn leader_id(&self) -> (r: &LID)\n        ensures *r == self.leader_id,\n    {\n        &self.leader_id\n", L_SPEC),
        ("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct Vote<LID>\n", "#[derive(Debug, Copy, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct Vote<LID>\n", L_T16),
        ("    type LeaderId = LID;\n\n    fn from_leader_id(leader_id: LID, committed: bool) -> Self {\n        Self { leader_id, committed }\n",
         "    type LeaderId = LID;\n\n    open spec fn constructible() -> bool { true }\n\n    open spec fn leader_id_spec(&self) -> LID { self.leader_id }\n\n    open spec fn committed_spec(&self) -> bool { self.committed }\n\n"
         # the trait's ensures repeated on the impl: Verus does not connect the trait-declared postcondition
         # to a struct-literal tail expression here (probe 2026-10-06); the impl's own ensures it does
         "    fn from_leader_id(leader_id: LID, committed: bool) -> (r: Self)\n        ensures r.leader_id_spec() == leader_id, r.committed_spec() == committed,\n    {\n        Self { leader_id, committed }\n", L_SPEC),
    ],
    ("openraft", "vote/non_committed.rs"): [
        ("    pub(crate) fn into_internal_vote(self) -> Vote<LID> {\n", "    pub(crate) fn into_internal_vote(self) -> (r: Vote<LID>)\n        ensures r.leader_id == self.leader_id, r.committed == false,\n    {\n", L_SPEC),
        ("#[derive(Debug, Clone)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct UncommittedVote<LID>\n", "#[derive(Debug, Copy)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct UncommittedVote<LID>\n", L_T16),
        ("    type LeaderId = LID;\n\n    fn from_leader_id(leader_id: LID, _committed: bool) -> Self {\n        Self { leader_id }\n",
         "    type LeaderId = LID;\n\n    open spec fn constructible() -> bool { false }   // [O3] `from_leader_id` ignores `committed`: not built through the generic path (as `CommittedVote`)\n\n    open spec fn leader_id_spec(&self) -> LID { self.leader_id }\n\n    open spec fn committed_spec(&self) -> bool { false }\n\n"
         "    fn from_leader_id(leader_id: LID, _committed: bool) -> (r: Self)\n        ensures r.leader_id_spec() == leader_id, r.committed_spec() == _committed,\n    {\n        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable\n        Self { leader_id }\n", L_SPEC),
        ("    pub(crate) fn new(leader_id: LID) -> Self {\n        Self { leader_id }\n",
         "    pub(crate) fn new(leader_id: LID) -> (r: Self)\n        ensures r.leader_id == leader_id,\n    {\n        Self { leader_id }\n", L_SPEC),
        ("    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> V {\n",
         "    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> (r: V)\n        requires V::constructible(),\n        ensures r.leader_id_spec() == self.leader_id, !r.committed_spec(),\n    {\n", L_SPEC),
    ],
    ("openraft", "vote/committed.rs"): [
        ("    pub(crate) fn into_internal_vote(self) -> Vote<LID> {\n", "    pub(crate) fn into_internal_vote(self) -> (r: Vote<LID>)\n        ensures r.leader_id == self.leader_id, r.committed == true,\n    {\n", L_SPEC),
        ("    pub(crate) fn committed_leader_id(&self) -> LID::Committed {\n", "    pub(crate) fn committed_leader_id(&self) -> (r: LID::Committed)\n        ensures r == self.leader_id.to_committed_spec(),\n    {\n", L_SPEC),
        ("#[derive(Debug, Clone)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct CommittedVote<LID>\n", "#[derive(Debug, Copy)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct CommittedVote<LID>\n", L_T16),
        ("    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> V {\n",
         "    pub(crate) fn into_vote<V: RaftVote<LeaderId = LID>>(self) -> (r: V)\n        requires V::constructible(),\n        ensures r.leader_id_spec() == self.leader_id, r.committed_spec(),\n    {\n", L_SPEC),
        ("    type LeaderId = LID;\n\n    fn from_leader_id(_leader_id: LID, _committed: bool) -> Self {\n        crate::ports::openraft::shims::verus_glue::unreachable!(\"CommittedVote should only be built from a Vote\")\n",
         "    type LeaderId = LID;\n\n    open spec fn constructible() -> bool { false }\n\n    open spec fn leader_id_spec(&self) -> LID { self.leader_id }\n\n    open spec fn committed_spec(&self) -> bool { true }\n\n"
         "    fn from_leader_id(_leader_id: LID, _committed: bool) -> Self {\n        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable\n        crate::ports::openraft::shims::verus_glue::unreachable!(\"CommittedVote should only be built from a Vote\")\n", L_SPEC),
        ("    pub(crate) fn new(leader_id: LID) -> Self {\n        Self { leader_id }\n",
         "    pub(crate) fn new(leader_id: LID) -> (r: Self)\n        ensures r.leader_id == leader_id,\n    {\n        Self { leader_id }\n", L_SPEC),
        ("    fn cmp(&self, other: &Self) -> Ordering {\n        let self_ref = RefVote::new(&self.leader_id, true);\n",
         "    // [O3] trusted: total only when the leader-id order is total (openraft's own assumption, stated in\n"
         "    // the comment above; the adv leader id of this type configuration is totally ordered), which the\n"
         "    // generic `unwrap` cannot show for a partial `LID`\n"
         "    #[verifier::external_body]\n"
         "    fn cmp(&self, other: &Self) -> Ordering {\n        let self_ref = RefVote::new(&self.leader_id, true);\n", L_TRUST),
    ],
    ("openraft", "vote/ref_vote.rs"): [
        ("        Vote::from_leader_id(self.leader_id.clone(), self.committed)\n", "        Vote::from_leader_id(*self.leader_id, self.committed)\n", L_T3),
        ("    pub(crate) fn new(leader_id: &'a LID, committed: bool) -> Self {\n        Self { leader_id, committed }\n",
         "    pub(crate) fn new(leader_id: &'a LID, committed: bool) -> (r: Self)\n        ensures r.leader_id == leader_id, r.committed == committed,\n    {\n        Self { leader_id, committed }\n", L_SPEC),
    ],
    ("openraft", "log_id/raft_log_id.rs"): [
        ("    fn new(leader_id: Self::CommittedLeaderId, index: u64) -> Self;\n",
         "    /// [O3] The log id's parts in specifications; `constructible`: whether `new` is available (not for\n"
         "    /// the reference forms, which abort).\n"
         "    spec fn constructible() -> bool;\n\n"
         "    spec fn leader_id_spec(&self) -> Self::CommittedLeaderId;\n\n"
         "    spec fn index_spec(&self) -> u64;\n\n"
         "    fn new(leader_id: Self::CommittedLeaderId, index: u64) -> (r: Self)\n"
         "        requires Self::constructible(),\n"
         "        ensures r.leader_id_spec() == leader_id, r.index_spec() == index;\n", L_SPEC),
        ("    fn committed_leader_id(&self) -> &Self::CommittedLeaderId;\n",
         "    fn committed_leader_id(&self) -> (r: &Self::CommittedLeaderId)\n        ensures *r == self.leader_id_spec();\n", L_SPEC),
        ("    fn index(&self) -> u64;\n", "    fn index(&self) -> (r: u64)\n        ensures r == self.index_spec();\n", L_SPEC),
        ("    type CommittedLeaderId = T::CommittedLeaderId;\n\n    fn new(_leader_id: Self::CommittedLeaderId, _index: u64) -> Self {\n        crate::ports::openraft::shims::verus_glue::unreachable!(",
         "    type CommittedLeaderId = T::CommittedLeaderId;\n\n    open spec fn constructible() -> bool { false }\n\n    open spec fn leader_id_spec(&self) -> T::CommittedLeaderId { <T as RaftLogId>::leader_id_spec(*self) }\n\n    open spec fn index_spec(&self) -> u64 { <T as RaftLogId>::index_spec(*self) }\n\n"
         "    fn new(_leader_id: Self::CommittedLeaderId, _index: u64) -> Self {\n        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable\n        crate::ports::openraft::shims::verus_glue::unreachable!(", L_SPEC),
        ("    fn committed_leader_id(&self) -> &Self::CommittedLeaderId {\n        T::committed_leader_id(self)\n",
         "    fn committed_leader_id(&self) -> (r: &Self::CommittedLeaderId)\n        ensures *r == self.leader_id_spec(),\n    {\n        T::committed_leader_id(self)\n", L_SPEC),
        ("    fn index(&self) -> u64 {\n        T::index(self)\n", "    fn index(&self) -> (r: u64)\n        ensures r == self.index_spec(),\n    {\n        T::index(self)\n", L_SPEC),
    ],
    ("openraft", "log_id/mod.rs"): [
        ("    pub fn committed_leader_id(&self) -> &CLID {\n        RaftLogId::committed_leader_id(self)\n", "    pub fn committed_leader_id(&self) -> (r: &CLID)\n        ensures *r == self.leader_id,\n    {\n        RaftLogId::committed_leader_id(self)\n", L_SPEC),
        ("    pub fn index(&self) -> u64 {\n        RaftLogId::index(self)\n", "    pub fn index(&self) -> (r: u64)\n        ensures r == self.index,\n    {\n        RaftLogId::index(self)\n", L_SPEC),
        ("    pub fn new(leader_id: CLID, index: u64) -> Self {\n        RaftLogId::new(leader_id, index)\n",
         "    pub fn new(leader_id: CLID, index: u64) -> (r: Self)\n        ensures r.leader_id == leader_id, r.index == index,\n    {\n        LogId { leader_id, index }\n", L_T3),
        ("#[derive(Debug, Clone, PartialOrd, Ord, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct LogId<CLID>\n", "#[derive(Debug, Copy, PartialOrd, Ord, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct LogId<CLID>\n", L_T16),
        ("impl<CLID> Copy for LogId<CLID> where CLID: RaftCommittedLeaderId + Copy {}\n", "", L_T16),
        ("    type CommittedLeaderId = CLID;\n\n    fn new(leader_id: CLID, index: u64) -> Self {\n        LogId { leader_id, index }\n",
         "    type CommittedLeaderId = CLID;\n\n    open spec fn constructible() -> bool { true }\n\n    open spec fn leader_id_spec(&self) -> CLID { self.leader_id }\n\n    open spec fn index_spec(&self) -> u64 { self.index }\n\n"
         "    fn new(leader_id: CLID, index: u64) -> (r: Self)\n        ensures r.leader_id_spec() == leader_id, r.index_spec() == index,\n    {\n        LogId { leader_id, index }\n", L_SPEC),
        ("    fn committed_leader_id(&self) -> &CLID {\n        &self.leader_id\n",
         "    fn committed_leader_id(&self) -> (r: &CLID)\n        ensures *r == self.leader_id_spec(),\n    {\n        &self.leader_id\n", L_SPEC),
        ("    fn index(&self) -> u64 {\n        self.index\n", "    fn index(&self) -> (r: u64)\n        ensures r == self.index_spec(),\n    {\n        self.index\n", L_SPEC),
    ],
    ("openraft", "log_id/ref_log_id.rs"): [
        ("    pub(crate) fn committed_leader_id(&self) -> &'l CLID {\n        self.leader_id\n", "    pub(crate) fn committed_leader_id(&self) -> (r: &'l CLID)\n        ensures r == self.leader_id,\n    {\n        self.leader_id\n", L_SPEC),
        ("    pub(crate) fn index(&self) -> u64 {\n        self.index\n", "    pub(crate) fn index(&self) -> (r: u64)\n        ensures r == self.index,\n    {\n        self.index\n", L_SPEC),
        ("    pub(crate) fn into_log_id(self) -> LogId<CLID> {\n        LogId::<CLID>::new(self.leader_id.clone(), self.index)\n",
         "    pub(crate) fn into_log_id(self) -> (r: LogId<CLID>)\n        ensures r.leader_id == *self.leader_id, r.index == self.index,\n    {\n        LogId { leader_id: *self.leader_id, index: self.index }\n", L_T3),
        ("#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]\npub struct RefLogId<'k, CLID>\n", "#[derive(Debug, Copy, PartialEq, Eq, PartialOrd, Ord)]\npub struct RefLogId<'k, CLID>\n", L_T16),
        ("    pub(crate) fn new(leader_id: &'l CLID, index: u64) -> Self {\n        RefLogId { leader_id, index }\n",
         "    pub(crate) fn new(leader_id: &'l CLID, index: u64) -> (r: Self)\n        ensures r.leader_id == leader_id, r.index == index,\n    {\n        RefLogId { leader_id, index }\n", L_SPEC),
        ("    type CommittedLeaderId = CLID;\n\n    fn new(_leader_id: CLID, _index: u64) -> Self {\n        crate::ports::openraft::shims::verus_glue::unreachable!(",
         "    type CommittedLeaderId = CLID;\n\n    open spec fn constructible() -> bool { false }\n\n    open spec fn leader_id_spec(&self) -> CLID { *self.leader_id }\n\n    open spec fn index_spec(&self) -> u64 { self.index }\n\n"
         "    fn new(_leader_id: CLID, _index: u64) -> Self {\n        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable\n        crate::ports::openraft::shims::verus_glue::unreachable!(", L_SPEC),
        ("    fn committed_leader_id(&self) -> &CLID {\n        self.leader_id\n",
         "    fn committed_leader_id(&self) -> (r: &CLID)\n        ensures *r == self.leader_id_spec(),\n    {\n        self.leader_id\n", L_SPEC),
        ("    fn index(&self) -> u64 {\n        self.index\n", "    fn index(&self) -> (r: u64)\n        ensures r == self.index_spec(),\n    {\n        self.index\n", L_SPEC),
    ],
    ("openraft", "log_id/log_id_option_ext.rs"): [
        ("    fn index(&self) -> Option<u64>;\n", "    spec fn index_spec(&self) -> Option<u64>;\n\n    fn index(&self) -> (r: Option<u64>)\n        ensures r == self.index_spec();\n", L_SPEC),
        ("    fn next_index(&self) -> u64;\n", "    spec fn next_index_spec(&self) -> u64;\n\n    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec();\n", L_SPEC),
        ("    fn index(&self) -> Option<u64> {\n        self.as_ref().map(|x| x.index())\n",
         "    open spec fn index_spec(&self) -> Option<u64> { match self { None => None, Some(x) => Some(x.index_spec()) } }\n\n"
         "    open spec fn next_index_spec(&self) -> u64 { match self { None => 0, Some(x) => " + G + "succ_spec(x.index_spec()) } }\n\n"
         "    fn index(&self) -> (r: Option<u64>)\n        ensures r == self.index_spec(),\n    {\n        match self.as_ref() { None => None, Some(x) => Some(x.index()) }\n", L_SPEC),
        ("    fn next_index(&self) -> u64 {\n        match self {\n            None => 0,\n            Some(log_id) => ",
         "    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec(),\n    {\n        match self {\n            None => 0,\n            Some(log_id) => ", L_SPEC),
    ],
    ("openraft", "log_id/option_raft_log_id_ext.rs"): [
        ("    fn to_ref(&self) -> Option<RefLogId<'_, T::CommittedLeaderId>> {\n        self.as_ref().map(|x| x.to_ref())\n",
         "    fn to_ref(&self) -> (r: Option<RefLogId<'_, T::CommittedLeaderId>>)\n        ensures r is Some == self is Some, r is Some ==> crate::ports::openraft::log_id::log_id_of(r.unwrap()) == crate::ports::openraft::log_id::log_id_of(self.unwrap()),\n    {\n        match self.as_ref() { None => None, Some(x) => Some(x.to_ref()) }\n", L_T3),
        ("    fn index(&self) -> Option<u64>;\n", "    spec fn index_spec(&self) -> Option<u64>;\n\n    fn index(&self) -> (r: Option<u64>)\n        ensures r == self.index_spec();\n", L_SPEC),
        ("    fn next_index(&self) -> u64;\n", "    spec fn next_index_spec(&self) -> u64;\n\n    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec();\n", L_SPEC),
        ("    fn index(&self) -> Option<u64> {\n        self.as_ref().map(|x| x.index())\n",
         "    open spec fn index_spec(&self) -> Option<u64> { match self { None => None, Some(x) => Some(x.index_spec()) } }\n\n"
         "    open spec fn next_index_spec(&self) -> u64 { match self { None => 0, Some(x) => " + G + "succ_spec(x.index_spec()) } }\n\n"
         "    fn index(&self) -> (r: Option<u64>)\n        ensures r == self.index_spec(),\n    {\n        match self.as_ref() { None => None, Some(x) => Some(x.index()) }\n", L_SPEC),
        ("    fn next_index(&self) -> u64 {\n        match self {\n            None => 0,\n            Some(log_id) => ",
         "    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec(),\n    {\n        match self {\n            None => 0,\n            Some(log_id) => ", L_SPEC),
    ],
    ("openraft", "log_id/log_index_option_ext.rs"): [
        ("    fn next_index(&self) -> u64;\n", "    spec fn next_index_spec(&self) -> u64;\n\n    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec();\n", L_SPEC),
        ("    fn prev_index(&self) -> Self where Self: Sized;\n",
         "    /// [O3] `prev_index` aborts on `None`: available only when there is a value\n    spec fn has_prev(&self) -> bool;\n\n    fn prev_index(&self) -> Self where Self: Sized\n        requires self.has_prev();\n", L_SPEC),
        ("    fn next_index(&self) -> u64 {\n        match self {\n            None => 0,\n            Some(v) => ",
         "    open spec fn next_index_spec(&self) -> u64 { match self { None => 0, Some(v) => " + G + "succ_spec(*v) } }\n\n    open spec fn has_prev(&self) -> bool { self is Some }\n\n"
         "    fn next_index(&self) -> (r: u64)\n        ensures r == self.next_index_spec(),\n    {\n        match self {\n            None => 0,\n            Some(v) => ", L_SPEC),
        ("            None => {\n                crate::ports::openraft::shims::verus_glue::panic!(\"None has no previous value\");\n",
         "            None => {\n                proof { assert(self.has_prev()); }   // [O3] the precondition excludes this arm\n                crate::ports::openraft::shims::verus_glue::panic!(\"None has no previous value\");\n", L_SPEC),
    ],
    ("openraft", "progress/entry/mod.rs"): [
        ("    pub(crate) fn matching(&self) -> Option<&LogIdOf> {\n", "    pub(crate) fn matching(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.matching == Some(*x), None => self.matching is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn next_send(\n        &mut self,\n        log_state: &mut RaftState,\n        max_entries: u64,\n    ) -> Result<&Inflight, &Inflight> {\n",
         "    pub(crate) fn next_send(\n        &mut self,\n        log_state: &mut RaftState,\n        max_entries: u64,\n    ) -> Result<&Inflight, &Inflight>\n        requires self.data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&log_state.log_ids.last_spec()),\n        ensures log_state.vote == old(log_state).vote, log_state.log_ids == old(log_state).log_ids, log_state.membership_state == old(log_state).membership_state, log_state.io_state == old(log_state).io_state,\n    {\n", L_SPEC),
        ("#[derive(Clone, Debug)]\n#[derive(PartialEq, Eq)]\npub struct ProgressEntry\n", "#[derive(Clone, Copy, Debug)]\n#[derive(PartialEq, Eq)]\npub struct ProgressEntry\n", L_T16),
        ("#[derive(Clone, Debug)]\n#[derive(PartialEq, Eq)]\npub struct ProgressData\n", "#[derive(Clone, Copy, Debug)]\n#[derive(PartialEq, Eq)]\npub struct ProgressData\n", L_T16),
        ("    type Progress = Option<LogIdOf>;\n\n    fn id(&self) -> &Self::Id {\n        &self.id\n",
         "    type Progress = Option<LogIdOf>;\n\n    open spec fn id_spec(&self) -> Self::Id { self.id }\n\n    open spec fn progress_spec(&self) -> Option<LogIdOf> { self.matching }\n\n    fn id(&self) -> (r: &Self::Id)\n        ensures *r == self.id_spec(),\n    {\n        &self.id\n", L_SPEC),
        ("    fn progress(&self) -> &Self::Progress {\n        &self.matching\n", "    fn progress(&self) -> (r: &Self::Progress)\n        ensures *r == self.progress_spec(),\n    {\n        &self.matching\n", L_SPEC),
        ("    fn set_progress(&mut self, progress: Self::Progress) {\n        self.matching = progress;\n",
         "    fn set_progress(&mut self, progress: Self::Progress)\n        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),\n    {\n        self.matching = progress;\n", L_SPEC),
        ("    pub(crate) fn with_inflight(self, inflight: Inflight) -> Self {\n        let mut this = self;\n",
         "    pub(crate) fn with_inflight(self, inflight: Inflight) -> Self\n        requires self.data.inflight == Inflight::None,\n    {\n        let mut this = self;\n", L_SPEC),
        ("    fn calc_mid(matching_next: u64, end: u64) -> u64 {\n", "    fn calc_mid(matching_next: u64, end: u64) -> u64\n        requires matching_next <= end,\n    {\n", L_SPEC),
        ("    pub(crate) fn sending_start(&self) -> (u64, u64) {\n",
         "    pub(crate) fn sending_start(&self) -> (u64, u64)\n        requires <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.matching) <= self.data.searching_end,\n    {\n", L_SPEC),
    ],
    ("openraft", "progress/entry/update.rs"): [
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(matching.is_some(), \"a valid update can never set matching to None\");\n",
         "        proof {   // [O3] `!(matching <= old)` gives `matching >= old`: the log-id order is total\n            if let (Some(a), Some(b)) = (matching, self.entry.matching) { " + G + "lemma_log_id_order_total(a, b); }\n        }\n"
         "        crate::ports::openraft::shims::verus_glue::debug_assert!(matching.is_some(), \"a valid update can never set matching to None\");\n", L_SPEC),
        ("            crate::ports::openraft::shims::verus_glue::debug_assert!(\n                conflict >= self.entry.matching().next_index(),\n",
         "            // [O3, K8] host contract: without `allow_log_reversion` a follower never reports a conflict below\n            // the position it acknowledged (openraft's own run-time check; the gate K8 keeps the flag off)\n            crate::ports::openraft::shims::verus_glue::debug_assert_host!(\n                conflict >= self.entry.matching().next_index(),\n", L_HOST),
    ],
    ("openraft", "progress/inflight/mod.rs"): [
        ("#[derive(Clone, Debug)]\n#[derive(PartialEq, Eq)]\npub enum Inflight\n", "#[derive(Clone, Copy, Debug)]\n#[derive(PartialEq, Eq)]\npub enum Inflight\n", L_T16),
        ("impl Copy for Inflight\nwhere\n    LogIdOf: Copy,\n{\n}\n", "", L_T16),
        ("                crate::ports::openraft::shims::verus_glue::debug_assert!(upto >= log_id_range.prev);\n                crate::ports::openraft::shims::verus_glue::debug_assert!(upto <= log_id_range.last);\n",
         "                // [O3, K5] host contract: a payload acknowledgement reports a position within the request's range\n                crate::ports::openraft::shims::verus_glue::debug_assert_host!(upto >= log_id_range.prev);\n                crate::ports::openraft::shims::verus_glue::debug_assert_host!(upto <= log_id_range.last);\n", L_HOST),
        ("                crate::ports::openraft::shims::verus_glue::debug_assert!(&upto >= prev);\n",
         "                // [O3, K5] host contract: a pipelined acknowledgement does not go backwards\n                crate::ports::openraft::shims::verus_glue::debug_assert_host!(&upto >= prev);\n", L_HOST),
        ("                crate::ports::openraft::shims::verus_glue::unreachable!(\"sending snapshot should not conflict\");\n",
         "                // [O3, K5] host contract: a snapshot request draws no conflict reply\n                crate::ports::openraft::shims::verus_glue::unreachable_host!(\"sending snapshot should not conflict\");\n", L_HOST),
    ],
    ("openraft", "utime.rs"): [
        ("    pub(crate) fn update(&mut self, now: I, lease: Duration, data: T) {\n", "    pub(crate) fn update(&mut self, now: I, lease: Duration, data: T)\n        ensures self.data == data,\n    {\n", L_SPEC),
        ("    pub(crate) fn touch(&mut self, now: I, lease: Duration) {\n", "    pub(crate) fn touch(&mut self, now: I, lease: Duration)\n        ensures self.data == old(self).data,\n    {\n", L_SPEC),
        ("    pub(crate) fn disable_lease(&mut self) {\n", "    pub(crate) fn disable_lease(&mut self)\n        ensures self.data == old(self).data,\n    {\n", L_SPEC),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            Some(now) >= self.last_update,\n",
         "        // [O3, K6] host contract: the clock is monotonic (openraft's own run-time check)\n        crate::ports::openraft::shims::verus_glue::debug_assert_host!(\n            Some(now) >= self.last_update,\n", L_HOST),
    ],
    ("openraft", "engine/leader_log_ids.rs"): [
        ("#[derive(Debug, Clone, PartialEq, Eq)]\npub struct LeaderLogIds<CLID>\n", "#[derive(Debug, Copy, PartialEq, Eq)]\npub struct LeaderLogIds<CLID>\n", L_T16),
        ("    pub(crate) fn new_single(log_id: LogId<CLID>) -> Self {\n", "    pub(crate) fn new_single(log_id: LogId<CLID>) -> (r: Self)\n        ensures r.committed_leader_id == log_id.leader_id, r.first == log_id.index, r.last == log_id.index,\n    {\n", L_SPEC),
        ("            committed_leader_id: log_id.committed_leader_id().clone(),\n", "            committed_leader_id: *log_id.committed_leader_id(),\n", L_T3),
        ("        LogId::<CLID>::new(self.committed_leader_id.clone(), self.first)\n", "        LogId::<CLID>::new(self.committed_leader_id, self.first)\n", L_T3),
        ("        LogId::<CLID>::new(self.committed_leader_id.clone(), self.last)\n", "        LogId::<CLID>::new(self.committed_leader_id, self.last)\n", L_T3),
        ("        LogId::<CLID>::new(self.committed_leader_id.clone(), index)\n", "        LogId::<CLID>::new(self.committed_leader_id, index)\n", L_T3),
        ("    pub(crate) fn first_log_id(&self) -> LogId<CLID> {\n", "    pub(crate) fn first_log_id(&self) -> (r: LogId<CLID>)\n        ensures r.leader_id == self.committed_leader_id, r.index == self.first,\n    {\n", L_SPEC),
        ("    pub(crate) fn last_log_id(&self) -> LogId<CLID> {\n", "    pub(crate) fn last_log_id(&self) -> (r: LogId<CLID>)\n        ensures r.leader_id == self.committed_leader_id, r.index == self.last,\n    {\n", L_SPEC),
        ("    pub(crate) fn new(committed_leader_id: CLID, first: u64, last: u64) -> Self {\n",
         "    pub(crate) fn new(committed_leader_id: CLID, first: u64, last: u64) -> (r: Self)\n        requires first <= last,\n        ensures r.committed_leader_id == committed_leader_id, r.first == first, r.last == last,\n    {\n", L_SPEC),
        ("    pub(crate) fn first_ref(&self) -> RefLogId<'_, CLID> {\n",
         "    pub(crate) fn first_ref(&self) -> (r: RefLogId<'_, CLID>)\n        ensures *r.leader_id == self.committed_leader_id, r.index == self.first,\n    {\n", L_SPEC),
        ("    pub(crate) fn last_ref(&self) -> RefLogId<'_, CLID> {\n",
         "    pub(crate) fn last_ref(&self) -> (r: RefLogId<'_, CLID>)\n        ensures *r.leader_id == self.committed_leader_id, r.index == self.last,\n    {\n", L_SPEC),
        ("    pub(crate) fn get(&self, index: u64) -> LogId<CLID> {\n",
         "    pub(crate) fn get(&self, index: u64) -> LogId<CLID>\n        requires self.first <= index <= self.last,\n    {\n", L_SPEC),
        ("    pub(crate) fn ref_at(&self, index: u64) -> RefLogId<'_, CLID> {\n",
         "    pub(crate) fn ref_at(&self, index: u64) -> RefLogId<'_, CLID>\n        requires self.first <= index <= self.last,\n    {\n", L_SPEC),
    ],
    ("openraft", "raft_state/io_state/io_progress.rs"): [
        ("    pub(crate) fn try_update_all(&mut self, value: T)\n    where T: Clone {\n",
         "    pub(crate) fn try_update_all(&mut self, value: T)\n    where T: Clone\n        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(), crate::ports::openraft::shims::verus_glue::clone_is_identity::<T>(),\n    {\n", L_SPEC),
        ("    pub(crate) fn try_accept(&mut self, new_accepted: T) {\n", "    pub(crate) fn try_accept(&mut self, new_accepted: T)\n        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),\n    {\n", L_SPEC),
        ("    pub(crate) fn try_submit(&mut self, new_submitted: T) {\n", "    pub(crate) fn try_submit(&mut self, new_submitted: T)\n        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),\n    {\n", L_SPEC),
        ("    pub(crate) fn try_flush(&mut self, new_flushed: T) {\n", "    pub(crate) fn try_flush(&mut self, new_flushed: T)\n        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),\n        ensures self.accepted == old(self).accepted, self.submitted == old(self).submitted,\n    {\n", L_SPEC),
        ("    pub(crate) fn accepted(&self) -> Option<&T> {\n", "    pub(crate) fn accepted(&self) -> (r: Option<&T>)\n        ensures match r { Some(x) => self.accepted == Some(*x), None => self.accepted is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn submitted(&self) -> Option<&T> {\n", "    pub(crate) fn submitted(&self) -> (r: Option<&T>)\n        ensures match r { Some(x) => self.submitted == Some(*x), None => self.submitted is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn flushed(&self) -> Option<&T> {\n", "    pub(crate) fn flushed(&self) -> (r: Option<&T>)\n        ensures match r { Some(x) => self.flushed == Some(*x), None => self.flushed is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn accept(&mut self, new_accepted: T) {\n",
         "    pub(crate) fn accept(&mut self, new_accepted: T)\n        requires " + G + "cursor_le::<T>(old(self).accepted, new_accepted),\n        ensures self.accepted == Some(new_accepted), self.submitted == old(self).submitted, self.flushed == old(self).flushed,\n    {\n", L_SPEC),
        ("    pub(crate) fn submit(&mut self, new_submitted: T) {\n",
         "    pub(crate) fn submit(&mut self, new_submitted: T)\n        requires " + G + "cursor_le::<T>(old(self).submitted, new_submitted),\n        ensures self.submitted == Some(new_submitted), self.accepted == old(self).accepted, self.flushed == old(self).flushed,\n    {\n", L_SPEC),
        ("    pub(crate) fn flush(&mut self, new_flushed: T) {\n",
         "    pub(crate) fn flush(&mut self, new_flushed: T)\n        requires " + G + "cursor_le::<T>(old(self).flushed, new_flushed),\n        ensures self.flushed == Some(new_flushed), self.accepted == old(self).accepted, self.submitted == old(self).submitted,\n    {\n", L_SPEC),
        ("    fn advance(cursor: &mut Option<T>, stage: &str, new_value: T) {\n        if true {\n            crate::ports::openraft::shims::verus_glue::assert!(\n                cursor.as_ref().is_none_or(|current| current <= &new_value),\n",
         "    fn advance(cursor: &mut Option<T>, stage: &str, new_value: T)\n        requires " + G + "cursor_le::<T>(*old(cursor), new_value),\n        ensures *cursor == Some(new_value),\n    {\n        if true {\n            crate::ports::openraft::shims::verus_glue::assert!(\n                match cursor.as_ref() { None => true, Some(current) => current <= &new_value },\n", L_SPEC),
    ],
    ("openraft", "proposer/leader.rs"): [
        ("        *self\n            .clock_progress\n            .increase_to(target, Some(sending_time))\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(22, exists|i: int| 0 <= i < self.clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[i]) == *target); }   // [O3, B row 22]\n        *self\n            .clock_progress\n            .increase_to(target, Some(sending_time))\n", L_BROW),
        ("        let first_ref = last_leader_log_ids.as_ref().map(|x| x.first_ref());\n        let last_ref = last_leader_log_ids.as_ref().map(|x| x.last_ref());\n",
         "        let first_ref = match last_leader_log_ids.as_ref() { Some(x) => Some(x.first_ref()), None => None };   // [O3, T3] `Option::map` with a closure (no postcondition)\n        let last_ref = match last_leader_log_ids.as_ref() { Some(x) => Some(x.last_ref()), None => None };\n", L_T3),
        ("        let last_log_id = last_ref.map(|r| r.into_log_id());\n", "        let last_log_id = match last_ref { Some(r) => Some(r.into_log_id()), None => None };\n", L_T3),
        ("    pub(crate) fn last_log_id(&self) -> Option<&LogIdOf> {\n        self.last_log_id.as_ref()\n", "    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.last_log_id == Some(*x), None => self.last_log_id is None },\n    {\n        self.last_log_id.as_ref()\n", L_SPEC),
        ("    pub(crate) fn committed_vote_ref(&self) -> &CommittedVoteOf {\n", "    pub(crate) fn committed_vote_ref(&self) -> (r: &CommittedVoteOf)\n        ensures *r == self.committed_vote,\n    {\n", L_SPEC),
        ("    pub(crate) fn get_transfer_to(&self) -> Option<&<C as crate::ports::openraft::RaftTypeConfig>::NodeId> {\n", "    pub(crate) fn get_transfer_to(&self) -> (r: Option<&<C as crate::ports::openraft::RaftTypeConfig>::NodeId>)\n        ensures r is Some == self.transfer_to is Some,\n    {\n", L_SPEC),
        ("        if let Some(ref log_ids) = last_leader_log_ids {\n", "        if let Some(log_ids) = &last_leader_log_ids {\n", L_T3),
        ("        self.clock_progress.iter().next().unwrap_glue().id == leader_node_id\n", "        self.clock_progress.entries[0].id == leader_node_id   // [O3, T3] the first entry (`iter().next()`)\n", L_T3),
        ("        clock_progress.increase_to(&leader_node_id, Some(now));\n",
         "        proof { " + G + "lemma_progress_facts_instant(); " + G + "lemma_eq_structural_u64(); }\n        clock_progress.increase_to(&leader_node_id, Some(now));\n", L_SPEC),
        ("    pub(crate) fn update_clock(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId, sending_time: InstantOf) -> Option<InstantOf> {\n        let leader_node_id = self.committed_vote.to_leader_node_id();\n",
         "    pub(crate) fn update_clock(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId, sending_time: InstantOf) -> Option<InstantOf>\n        requires exists|i: int| 0 <= i < self.clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[i]) == *target,\n    {\n        proof { " + G + "lemma_progress_facts_instant(); " + G + "lemma_eq_structural_u64(); }\n        let leader_node_id = self.committed_vote.to_leader_node_id();\n", L_SPEC),
        ("    pub(crate) fn is_lease_valid(&self, leader_lease: Duration) -> bool {\n", "    pub(crate) fn is_lease_valid(&self, leader_lease: Duration) -> bool\n        requires self.clock_progress.voter_count <= self.clock_progress.entries.len(),\n    {\n", L_SPEC),
        ("        id_gen: SharedIdGenerator,\n    ) -> Self {\n        let cl_id = vote.committed_leader_id();\n",
         "        id_gen: SharedIdGenerator,\n    ) -> (r: Self)\n        requires match last_leader_log_ids { None => true, Some(l) => <CommittedLeaderIdOf as " + PS + ">::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id), &l.committed_leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },\n        ensures r.transfer_to is None, r.committed_vote == vote, r.wf(), r.last_log_id == (match last_leader_log_ids { None => None, Some(l) => Some(crate::ports::openraft::log_id::LogId { leader_id: l.committed_leader_id, index: l.last }) }),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n        let cl_id = vote.committed_leader_id();\n", L_SPEC),
        ("        let noop_log_id = if first_ref.as_ref().map(|x| x.committed_leader_id()) == Some(&cl_id) {\n",
         "        let noop_log_id = if (match first_ref.as_ref() { Some(x) => x.committed_leader_id() == &cl_id, None => false }) {\n", L_T3),
        ("    pub(crate) fn assign_log_ids(&mut self, count: usize) -> Option<LeaderLogIds<CommittedLeaderIdOf>> {\n",
         "    pub(crate) fn assign_log_ids(&mut self, count: usize) -> (r: Option<LeaderLogIds<CommittedLeaderIdOf>>)\n        requires self.transfer_to is None,\n        ensures\n            r is None ==> count == 0 && *self == *old(self),\n            r is Some ==> r.unwrap().committed_leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.committed_vote.leader_id)\n                && r.unwrap().first == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(self).last_log_id) && r.unwrap().first <= r.unwrap().last\n                && self.last_log_id == Some(crate::ports::openraft::log_id::LogId { leader_id: r.unwrap().committed_leader_id, index: r.unwrap().last }),\n            self.committed_vote == old(self).committed_vote, self.transfer_to == old(self).transfer_to, self.progress == old(self).progress, self.clock_progress == old(self).clock_progress, self.noop_log_id == old(self).noop_log_id, r is Some && r.unwrap().first as int + count as int - 1 <= u64::MAX as int ==> r.unwrap().last as int == r.unwrap().first as int + count as int - 1,\n    {\n", L_SPEC),
        ("    pub(crate) fn is_self_quorum(&self) -> bool {\n",
         "    pub(crate) fn is_self_quorum(&self) -> bool\n        requires self.clock_progress.voter_count <= self.clock_progress.entries.len(),\n    {\n", L_SPEC),
    ],
    ("openraft", "proposer/candidate.rs"): [
        ("        let last_leader_log_ids = last.cloned().map(LeaderLogIds::new_single);\n", "        let last_leader_log_ids = match last.cloned() { Some(l) => Some(LeaderLogIds::new_single(l)), None => None };   // [O3, T3] `Option::map` (no postcondition)\n", L_T3),
        ("    pub(crate) fn grant_by(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool {\n", "    pub(crate) fn grant_by(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool\n        requires self.wf(),\n        ensures self.vote == old(self).vote, self.last_log_id == old(self).last_log_id, self.wf(),\n    {\n", L_SPEC),
        ("        progress_id_gen: SharedIdGenerator,\n    ) -> Self {\n        Self {\n            starting_time,\n", "        progress_id_gen: SharedIdGenerator,\n    ) -> (r: Self)\n        ensures r.vote == vote, r.last_log_id == last_log_id, r.wf(),\n    {\n        Self {\n            starting_time,\n", L_SPEC),
        ("    pub(crate) fn vote_ref(&self) -> &VoteOf {\n", "    pub(crate) fn vote_ref(&self) -> (r: &VoteOf)\n        ensures *r == self.vote,\n    {\n", L_SPEC),
        ("    pub(crate) fn last_log_id(&self) -> Option<&LogIdOf> {\n", "    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.last_log_id == Some(*x), None => self.last_log_id is None },\n    {\n", L_SPEC),
        ("        let Some(granted) = self.progress.update_progress(target, true) else {\n",
         "        proof { " + G + "lemma_progress_facts_bool(); " + G + "lemma_bool_order(); " + G + "lemma_eq_structural_u64(); }\n        let Some(granted) = self.progress.update_progress(target, true) else {\n", L_SPEC),
        ("    pub(crate) fn into_leader(self) -> Leader<QS> {\n",
         "    pub(crate) fn into_leader(self) -> (r: Leader<QS>)\n        requires !self.vote.committed_spec(), match self.last_log_id { None => true, Some(l) => <crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },\n        ensures r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.leader_id, r.last_log_id == self.last_log_id,\n    {\n", L_SPEC),
    ],
    ("openraft", "vote/leader_id/raft_leader_id.rs"): [
        ("    fn new(term: Self::Term, node_id: Self::NodeId) -> Self;\n", "    fn new(term: Self::Term, node_id: Self::NodeId) -> (r: Self)\n        ensures <Self as RaftLeaderId>::term_spec(&r) == term, <Self as RaftLeaderId>::node_id_spec(&r) == node_id;\n", L_SPEC),
        ("    fn term(&self) -> Self::Term;\n", "    /// [O3] the term in specifications\n    spec fn term_spec(&self) -> Self::Term;\n\n    fn term(&self) -> (r: Self::Term)\n        ensures r == <Self as RaftLeaderId>::term_spec(self);\n", L_SPEC),
        ("    fn node_id(&self) -> &Self::NodeId;\n", "    /// [O3] the node id in specifications\n    spec fn node_id_spec(&self) -> Self::NodeId;\n\n    fn node_id(&self) -> (r: &Self::NodeId)\n        ensures *r == <Self as RaftLeaderId>::node_id_spec(self);\n", L_SPEC),
        ("    Self: OptionalFeatures + PartialOrd + Eq + Clone + Debug + Display + 'static,\n", "    Self: OptionalFeatures + PartialOrd + Eq + Clone + Copy + Debug + Display + 'static,\n", L_T16),
        ("    fn to_committed(&self) -> Self::Committed;\n",
         "    /// [O3] `to_committed` in specifications\n    spec fn to_committed_spec(&self) -> Self::Committed;\n\n    fn to_committed(&self) -> (r: Self::Committed)\n        ensures r == <Self as RaftLeaderId>::to_committed_spec(self);\n", L_SPEC),
    ],
    ("openraft", "vote/leader_id/leader_id_adv.rs"): [
        ("    fn new(term: Term, node_id: NID) -> Self {\n        Self { term, node_id }\n    }\n\n    fn term(&self) -> Term {\n        self.term\n    }\n", "    fn new(term: Term, node_id: NID) -> (r: Self)\n        ensures r.term_spec() == term, r.node_id_spec() == node_id,\n    {\n        Self { term, node_id }\n    }\n\n    open spec fn term_spec(&self) -> Term { self.term }\n\n    fn term(&self) -> (r: Term)\n        ensures r == self.term_spec(),\n    {\n        self.term\n    }\n", L_SPEC),
        ("    fn node_id(&self) -> &NID {\n        &self.node_id\n", "    open spec fn node_id_spec(&self) -> NID { self.node_id }\n\n    fn node_id(&self) -> (r: &NID)\n        ensures *r == self.node_id_spec(),\n    {\n        &self.node_id\n", L_SPEC),
        ("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n#[derive(PartialOrd, Ord)]\n", "#[derive(Debug, Copy, PartialEq, Eq)]\n#[derive(PartialOrd, Ord)]\n", L_T16),
        ("    fn to_committed(&self) -> Self::Committed {\n        self.clone()\n",
         "    open spec fn to_committed_spec(&self) -> Self { *self }\n\n    fn to_committed(&self) -> (r: Self::Committed)\n        ensures r == self.to_committed_spec(),\n    {\n        self.clone()\n", L_SPEC),
    ],
    ("quorum-set", "progress/vec_progress_entry.rs"): [
        ("    fn id(&self) -> &Self::Id;\n",
         "    /// [O3] The entry's parts in specifications\n    spec fn id_spec(&self) -> Self::Id;\n\n    spec fn progress_spec(&self) -> Self::Progress;\n\n    fn id(&self) -> (r: &Self::Id)\n        ensures *r == <Self as VecProgressEntry>::id_spec(self);\n", L_SPEC),
        ("    fn progress(&self) -> &Self::Progress;\n", "    fn progress(&self) -> (r: &Self::Progress)\n        ensures *r == <Self as VecProgressEntry>::progress_spec(self);\n", L_SPEC),
        ("    fn set_progress(&mut self, progress: Self::Progress);\n",
         "    fn set_progress(&mut self, progress: Self::Progress)\n        ensures <Self as VecProgressEntry>::progress_spec(self) == progress, <Self as VecProgressEntry>::id_spec(self) == <Self as VecProgressEntry>::id_spec(old(self));\n", L_SPEC),
        ("    type Id = ID;\n    type Progress = Progress;\n\n    fn id(&self) -> &Self::Id {\n        &self.0\n",
         "    type Id = ID;\n    type Progress = Progress;\n\n    open spec fn id_spec(&self) -> ID { self.0 }\n\n    open spec fn progress_spec(&self) -> Progress { self.1 }\n\n    fn id(&self) -> (r: &Self::Id)\n        ensures *r == self.id_spec(),\n    {\n        &self.0\n", L_SPEC),
        ("    fn progress(&self) -> &Self::Progress {\n        &self.1\n", "    fn progress(&self) -> (r: &Self::Progress)\n        ensures *r == self.progress_spec(),\n    {\n        &self.1\n", L_SPEC),
        ("    fn set_progress(&mut self, progress: Self::Progress) {\n        self.1 = progress;\n",
         "    fn set_progress(&mut self, progress: Self::Progress)\n        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),\n    {\n        self.1 = progress;\n", L_SPEC),
    ],
    ("quorum-set", "progress/id_val.rs"): [
        ("    fn progress(&self) -> &Self::Progress {\n        &self.val\n", "    fn progress(&self) -> (r: &Self::Progress)\n        ensures *r == self.progress_spec(),\n    {\n        &self.val\n", L_SPEC),
        ("    fn set_progress(&mut self, progress: Self::Progress) {\n        self.val = progress;\n",
         "    fn set_progress(&mut self, progress: Self::Progress)\n        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),\n    {\n        self.val = progress;\n", L_SPEC),
        ("    type Id = ID;\n    type Progress = Val;\n\n    fn id(&self) -> &Self::Id {\n        &self.id\n",
         "    type Id = ID;\n    type Progress = Val;\n\n    open spec fn id_spec(&self) -> ID { self.id }\n\n    open spec fn progress_spec(&self) -> Val { self.val }\n\n    fn id(&self) -> (r: &Self::Id)\n        ensures *r == self.id_spec(),\n    {\n        &self.id\n", L_SPEC),
    ],
    ("openraft", "engine/log_id_list.rs"): [
        ("        Self::push_key_log_id(&mut self.key_log_ids, new_log_id);\n    }\n", "        Self::push_key_log_id(&mut self.key_log_ids, new_log_id);\n        proof { assert(self.wf()) by { reveal(LogIdList::wf); } }   // [O3] the purged id stays below the first key\n    }\n", L_SPEC),
        ("    pub(crate) fn last_ref(&self) -> Option<RefLogId<'_, CLID>> {\n        self.last().map(|x| x.to_ref())\n", "    pub(crate) fn last_ref(&self) -> (r: Option<RefLogId<'_, CLID>>)\n        ensures r is Some == self.last_spec() is Some, r is Some ==> crate::ports::openraft::log_id::log_id_of(r.unwrap()) == self.last_spec().unwrap(),\n    {\n        match self.last() { Some(x) => Some(x.to_ref()), None => None }   // [O3, T3] `Option::map` with a closure (no postcondition)\n", L_T3),
        ("        if let Some(last_ent) = res.last_mut() {\n        if last_ent.committed_leader_id() == log_id.committed_leader_id() {\n",
         "        let n = res.len();\n        if n > 0 {\n        if res[n - 1].committed_leader_id() == log_id.committed_leader_id() {\n", L_T3),
        ("                log_id.index() >= last_ent.index(),\n                \"Binary search invariant violated: expected log_id.index({}) >= last_ent.index({})\",\n                log_id.index(),\n                last_ent.index()\n            );\n            *last_ent = log_id;\n",
         "                log_id.index() >= res[n - 1].index(),\n                \"Binary search invariant violated: expected log_id.index({}) >= last_ent.index({})\",\n                log_id.index(),\n                res[n - 1].index()\n            );\n            res.set(n - 1, log_id);\n", L_T3),
        ("        Some(LeaderLogIds::new(\n            last.committed_leader_id().clone(),\n            first_index,\n            last.index(),\n        ))\n",
         "        proof {   // [O3] the list is well formed: the previous key id lies below the last, the purged id below the first\n            if l >= 2 { assert(self.key_log_ids[l - 2].index < self.key_log_ids[l - 1].index); }\n            if l == 1 { if let Some(p) = self.purged { assert(p.index < self.key_log_ids[0].index); } }\n        }\n        Some(LeaderLogIds::new(\n            *last.committed_leader_id(),\n            first_index,\n            last.index(),\n        ))\n", L_SPEC),
        ("    pub(crate) fn extend<LID>(&mut self, new_ids: Vec<LID>)\n    where LID: RaftLogId<CommittedLeaderId = CLID>\n    {\n        for log_id in new_ids {\n            self.append(log_id.to_log_id());\n        }\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn extend<LID>(&mut self, new_ids: Vec<LID>)\n    where LID: RaftLogId<CommittedLeaderId = CLID>\n        requires\n            " + G + "clid_ok::<CLID>(),\n            self.wf(), new_ids.len() > 0 ==> match self.last_spec() { None => true, Some(l) => l.index < crate::ports::openraft::log_id::log_id_of(new_ids[0]).index },\n            forall|i: int, j: int| #![trigger new_ids[i], new_ids[j]] 0 < i < new_ids.len() && j == i - 1 ==> crate::ports::openraft::log_id::log_id_of(new_ids[j]).index < crate::ports::openraft::log_id::log_id_of(new_ids[i]).index,\n            new_ids.len() > 0 ==> match self.last_spec() { None => true, Some(l) => <LogId<CLID> as " + PS + ">::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_ids[0]), &l) == Some(core::cmp::Ordering::Greater) },\n            forall|i: int| 0 < i < new_ids.len() ==> <LogId<CLID> as " + PS + ">::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(#[trigger] new_ids[i]), &crate::ports::openraft::log_id::log_id_of(new_ids[i - 1])) == Some(core::cmp::Ordering::Greater),\n        ensures self.wf(), self.purged == old(self).purged, new_ids.len() > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[new_ids.len() - 1])), new_ids.len() == 0 ==> *self == *old(self)\n    {\n        // [O3, T3] the by-value `for` written as an index loop, so that the position carries the invariant\n        for i in 0..new_ids.len()\n            invariant\n                i == 0 ==> self.last_spec() == old(self).last_spec(),\n                i > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[i - 1])),\n                self.wf(), self.purged == old(self).purged, i == 0 ==> *self == *old(self),\n        {\n            self.append(new_ids[i].to_log_id());\n        }\n", L_SPEC),
        ("    fn push_key_log_id(res: &mut Vec<LogId<CLID>>, log_id: LogId<CLID>) {\n",
         "    fn push_key_log_id(res: &mut Vec<LogId<CLID>>, log_id: LogId<CLID>)\n        requires forall|i: int, j: int| #![trigger res[i], res[j]] 0 <= i < res.len() - 1 && j == i + 1 ==> res[i].index < res[j].index, res.len() > 0 ==> res[res.len() - 1].index < log_id.index, " + G + "clid_ok::<CLID>(), res.len() > 0 ==> <LogId<CLID> as " + PS + ">::partial_cmp_spec(&log_id, &res[res.len() - 1]) == Some(core::cmp::Ordering::Greater),\n        ensures res.len() > 0, res[res.len() - 1] == log_id,\n            forall|i: int, j: int| #![trigger res[i], res[j]] 0 <= i < res.len() - 1 && j == i + 1 ==> res[i].index < res[j].index,\n            old(res).len() > 0 ==> res[0].index >= old(res)[0].index, old(res).len() == 0 ==> res[0] == log_id,\n    {\n", L_SPEC),
        ("    pub(crate) fn extend_from_same_leader(&mut self, new_ids: LeaderLogIds<CLID>) {\n",
         "    pub(crate) fn extend_from_same_leader(&mut self, new_ids: LeaderLogIds<CLID>)\n        requires self.wf(), match self.last_spec() { None => true, Some(l) => l.index < new_ids.first }, " + G + "clid_ok::<CLID>(), new_ids.first <= new_ids.last, match self.last_spec() { None => true, Some(l) => <LogId<CLID> as " + PS + ">::partial_cmp_spec(&LogId { leader_id: new_ids.committed_leader_id, index: new_ids.first }, &l) == Some(core::cmp::Ordering::Greater) },\n        ensures self.wf(), self.last_spec() == Some(LogId { leader_id: new_ids.committed_leader_id, index: new_ids.last }), self.purged == old(self).purged\n    {\n        proof { reveal(LogIdList::wf); }\n", L_SPEC),
        ("    pub(crate) fn purge(&mut self, upto: &LogId<CLID>) {\n",
         "    pub(crate) fn purge(&mut self, upto: &LogId<CLID>)\n        requires " + G + "clid_ok::<CLID>(), upto.index >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.last_spec()) ==> match self.last_spec() { None => true, Some(l) => <LogId<CLID> as " + PS + ">::partial_cmp_spec(upto, &l) == Some(core::cmp::Ordering::Greater) },\n    {\n        proof { reveal(LogIdList::wf); }\n", L_SPEC),
        ("    pub(crate) fn by_last_leader(&self) -> Option<LeaderLogIds<CLID>> {\n",
         "    pub(crate) fn by_last_leader(&self) -> (r: Option<LeaderLogIds<CLID>>)\n        requires " + G + "clid_ok::<CLID>(), self.wf(),\n        ensures match r { None => self.last_spec() is None, Some(l) => self.last_spec() is Some && l.committed_leader_id == self.last_spec().unwrap().leader_id && l.last == self.last_spec().unwrap().index && l.first <= l.last },\n    {\n        proof { reveal(LogIdList::wf); }\n", L_SPEC),
        ("    pub(crate) fn first_index(&self) -> u64 {\n",
         "    pub(crate) fn first_index(&self) -> (r: u64)\n        ensures r == <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.purged),\n    {\n", L_SPEC),
        ("    pub fn last(&self) -> Option<&LogId<CLID>> {\n",
         "    pub fn last(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.last_spec() == Some(*x), None => self.last_spec() is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn append(&mut self, new_log_id: LogId<CLID>) {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn append(&mut self, new_log_id: LogId<CLID>)\n        requires self.wf(), match self.last_spec() { None => true, Some(l) => l.index < new_log_id.index }, " + G + "clid_ok::<CLID>(), match self.last_spec() { None => true, Some(l) => <LogId<CLID> as " + PS + ">::partial_cmp_spec(&new_log_id, &l) == Some(core::cmp::Ordering::Greater) },\n        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),\n    {\n        proof { assert(forall|i: int, j: int| #![trigger self.key_log_ids[i], self.key_log_ids[j]] 0 <= i < self.key_log_ids.len() - 1 && j == i + 1 ==> self.key_log_ids[i].index < self.key_log_ids[j].index) by { reveal(LogIdList::wf); } }\n", L_SPEC),
    ],
    ("openraft", "vote/leader_id/leader_id_std.rs"): [
        ("    fn new(term: Term, node_id: NID) -> Self {\n        Self {\n            term,\n            voted_for: node_id,\n        }\n    }\n\n    fn term(&self) -> Term {\n        self.term\n    }\n", "    fn new(term: Term, node_id: NID) -> (r: Self)\n        ensures r.term_spec() == term, r.node_id_spec() == node_id,\n    {\n        Self {\n            term,\n            voted_for: node_id,\n        }\n    }\n\n    open spec fn term_spec(&self) -> Term { self.term }\n\n    fn term(&self) -> (r: Term)\n        ensures r == self.term_spec(),\n    {\n        self.term\n    }\n", L_SPEC),
        ("    fn node_id(&self) -> &NID {\n        &self.voted_for\n", "    open spec fn node_id_spec(&self) -> NID { self.voted_for }\n\n    fn node_id(&self) -> (r: &NID)\n        ensures *r == self.node_id_spec(),\n    {\n        &self.voted_for\n", L_SPEC),
        ("    fn to_committed(&self) -> Self::Committed {\n        CommittedLeaderId::new(self.term)\n",
         "    open spec fn to_committed_spec(&self) -> Self::Committed { CommittedLeaderId { term: self.term } }\n\n    fn to_committed(&self) -> (r: Self::Committed)\n        ensures r == self.to_committed_spec(),\n    {\n        CommittedLeaderId::new(self.term)\n", L_SPEC),
        ("    pub fn new(term: Term) -> Self {\n        Self { term }\n",
         "    pub fn new(term: Term) -> (r: Self)\n        ensures r.term == term,\n    {\n        Self { term }\n", L_SPEC),
    ],
    ("openraft", "node.rs"): [
        ("where Self: Sized + OptionalFeatures + Eq + PartialEq + Ord + PartialOrd + Debug + Display + Hash + Clone + 'static\n",
         "where Self: Sized + OptionalFeatures + Eq + PartialEq + Ord + PartialOrd + Debug + Display + Hash + Clone + Copy + 'static\n", L_T16),
        ("impl<T> NodeId for T where T: Sized + OptionalFeatures + Eq + PartialEq + Ord + PartialOrd + Debug + Display + Hash + Clone + 'static\n",
         "impl<T> NodeId for T where T: Sized + OptionalFeatures + Eq + PartialEq + Ord + PartialOrd + Debug + Display + Hash + Clone + Copy + 'static\n", L_T16),
    ],
    ("openraft", "vote/leader_id/raft_committed_leader_id.rs"): [
        ("where Self: OptionalFeatures + Ord + Clone + Debug + Display + 'static\n", "where Self: OptionalFeatures + Ord + Clone + Copy + Debug + Display + 'static\n", L_T16),
        ("impl<T> RaftCommittedLeaderId for T where T: OptionalFeatures + Ord + Clone + Debug + Display + 'static {}\n",
         "impl<T> RaftCommittedLeaderId for T where T: OptionalFeatures + Ord + Clone + Copy + Debug + Display + 'static {}\n", L_T16),
    ],
    ("openraft", "raft_state/io_state/log_io_id.rs"): [
        ("    pub(crate) fn new(committed_vote: CommittedVoteOf, log_id: Option<LogIdOf>) -> Self {\n", "    pub(crate) fn new(committed_vote: CommittedVoteOf, log_id: Option<LogIdOf>) -> (r: Self)\n        ensures r.committed_vote == committed_vote, r.log_id == log_id,\n    {\n", L_SPEC),
        ("    pub(crate) fn to_io_id(&self) -> IOId {\n", "    pub(crate) fn to_io_id(&self) -> (r: IOId)\n        ensures r == IOId::Log(*self),\n    {\n", L_SPEC),
        ("#[derive(Debug, Clone)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd, Ord)]\npub struct LogIOId\n",
         "#[derive(Debug, Clone, Copy)]\n#[derive(PartialEq, Eq)]\n#[derive(PartialOrd, Ord)]\npub struct LogIOId\n", L_T16),
    ],
    ("openraft", "log_id_range.rs"): [
        ("impl Copy for LogIdRange\nwhere\n    LogIdOf: Copy,\n{\n}\n", "", L_T16),
        ("#[derive(Clone, Debug)]\n#[derive(PartialEq, Eq)]\npub struct LogIdRange\n", "#[derive(Clone, Copy, Debug)]\n#[derive(PartialEq, Eq)]\npub struct LogIdRange\n", L_T16),
    ],
    ("openraft", "raft_state/mod.rs"): [
        ("        self.update_local_committed(&local_committed);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(21, self.commit_ok(local_committed)); }   // [O3, B row 21]\n        self.update_local_committed(&local_committed);\n", L_BROW),
        ("    fn io_applied(&self) -> Option<&LogIdOf> {\n", "    open spec fn io_applied_spec(&self) -> Option<LogIdOf> { self.io_state.apply_progress.flushed }\n\n    fn io_applied(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.io_applied_spec() == Some(*x), None => self.io_applied_spec() is None },\n    {\n", L_SPEC),
        ("    fn io_snapshot_last_log_id(&self) -> Option<&LogIdOf> {\n", "    open spec fn io_snapshot_last_log_id_spec(&self) -> Option<LogIdOf> { self.io_state.snapshot.flushed }\n\n    fn io_snapshot_last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.io_snapshot_last_log_id_spec() == Some(*x), None => self.io_snapshot_last_log_id_spec() is None },\n    {\n", L_SPEC),
        ("    fn io_purged(&self) -> Option<&LogIdOf> {\n", "    open spec fn io_purged_spec(&self) -> Option<LogIdOf> { self.io_state.purged }\n\n    fn io_purged(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.io_purged_spec() == Some(*x), None => self.io_purged_spec() is None },\n    {\n", L_SPEC),
        ("    fn snapshot_last_log_id(&self) -> Option<&LogIdOf> {\n", "    open spec fn snapshot_last_log_id_spec(&self) -> Option<LogIdOf> { self.snapshot_meta.last_log_id }\n\n    fn snapshot_last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.snapshot_last_log_id_spec() == Some(*x), None => self.snapshot_last_log_id_spec() is None },\n    {\n", L_SPEC),
        ("    fn purge_upto(&self) -> Option<&LogIdOf> {\n", "    open spec fn purge_upto_spec(&self) -> Option<LogIdOf> { self.purge_upto }\n\n    fn purge_upto(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.purge_upto_spec() == Some(*x), None => self.purge_upto_spec() is None },\n    {\n", L_SPEC),
        ("    fn last_purged_log_id(&self) -> Option<&LogIdOf> {\n", "    open spec fn last_purged_log_id_spec(&self) -> Option<LogIdOf> { self.log_ids.purged }\n\n    fn last_purged_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.last_purged_log_id_spec() == Some(*x), None => self.last_purged_log_id_spec() is None },\n    {\n", L_SPEC),
        ("        self.log_ids.purged()\n    }\n", "        self.log_ids.purged.as_ref()   // [O3, T3] the accessor has no contract: the field is named\n    }\n", L_T3),
        ("    pub(crate) fn is_leading(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool {\n", "    pub(crate) fn is_leading(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)\n        ensures r ==> " + RLI + "node_id_spec(&self.vote.data.leader_id) == *id, vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>() ==> r == self.is_leading_spec(*id),\n    {\n", L_SPEC),
        ("    pub(crate) fn new_inflight_id(&mut self) -> InflightId {\n", "    pub(crate) fn new_inflight_id(&mut self) -> InflightId\n        ensures self.vote == old(self).vote, self.log_ids == old(self).log_ids, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state,\n    {\n", L_SPEC),
        ("        self.is_leading(id) && self.vote.is_committed()\n", "        self.is_leading(id) && self.vote.data.is_committed()   // [O3, T3] `Deref` is external\n", L_T3),
        ("            && self.vote.leader_node_id() == id\n", "            && self.vote.data.leader_node_id() == id   // [O3, T3] `Deref` is external\n", L_T3),
        ("    pub(crate) fn is_leader(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool {\n", "    pub(crate) fn is_leader(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)\n        ensures r ==> self.vote.data.committed, r ==> " + RLI + "node_id_spec(&self.vote.data.leader_id) == *id, vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>() ==> r == self.is_leader_spec(*id),\n    {\n", L_SPEC),
        ("    pub(crate) fn is_initialized(&self) -> bool {\n", "    pub(crate) fn is_initialized(&self) -> (r: bool)\n        ensures !r ==> self.log_ids.last_spec() is None,\n    {\n", L_SPEC),
        ("    pub fn vote_ref(&self) -> &VoteOf {\n", "    pub fn vote_ref(&self) -> (r: &VoteOf)\n        ensures *r == self.vote.data,\n    {\n        return &self.vote.data;   // [O3, T3] the `Deref` impl is external to Verus\n", L_SPEC),
        ("    pub(crate) fn update_local_committed(&mut self, committed: &Option<LogIdOf>) {\n",
         "    pub(crate) fn update_local_committed(&mut self, committed: &Option<LogIdOf>)\n        requires self.commit_ok(*committed),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("            let current_vote = curr_accepted.clone().map(|io_id| io_id.to_app_vote());\n",
         "            let current_vote = match curr_accepted.clone() { Some(io_id) => Some(io_id.to_app_vote()), None => None };\n", L_T3),
        ("    pub(crate) fn first_conflicting_index<Ent>(&self, entries: &[Ent]) -> usize\n    where Ent: RaftEntry<CommittedLeaderId = CommittedLeaderIdOf> {\n",
         "    pub(crate) fn first_conflicting_index<Ent>(&self, entries: &[Ent]) -> usize\n    where Ent: RaftEntry<CommittedLeaderId = CommittedLeaderIdOf>\n        requires forall|i: int| 0 <= i < entries.len() && #[trigger] entries[i].log_id_spec().index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec()), &self.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    fn committed(&self) -> Option<&LogIdOf> {\n        self.apply_progress().accepted()\n",
         "    open spec fn committed_spec(&self) -> Option<LogIdOf> { self.io_state.apply_progress.accepted }\n\n    fn committed(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.committed_spec() == Some(*x), None => self.committed_spec() is None },\n    {\n        self.apply_progress().accepted()\n", L_SPEC),
        ("            crate::ports::openraft::shims::verus_glue::assert!(\n                Some(new_vote.as_ref_vote()) >= current_vote.as_ref().map(|x| x.as_ref_vote()),\n",
         "            proof { if let Some(c) = curr_accepted { " + G + "lemma_ref_vote_order(c.io_vote_parts().0, c.io_vote_parts().1, accepted.io_vote_parts().0, accepted.io_vote_parts().1); } }\n            crate::ports::openraft::shims::verus_glue::assert!(\n                Some(new_vote.as_ref_vote()) >= current_vote.as_ref().map(|x| x.as_ref_vote()),\n", L_SPEC),
        ("    pub(crate) fn extend_log_ids_from_same_leader(&mut self, new_log_ids: LeaderLogIds<CommittedLeaderIdOf>) {\n",
         "    pub(crate) fn extend_log_ids_from_same_leader(&mut self, new_log_ids: LeaderLogIds<CommittedLeaderIdOf>)\n        requires self.log_ids.wf(), match self.log_ids.last_spec() { None => true, Some(l) => l.index < new_log_ids.first }, new_log_ids.first <= new_log_ids.last, match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.first }, &l) == Some(core::cmp::Ordering::Greater) },\n        ensures self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.log_ids.wf(), self.log_ids.last_spec() == Some(crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.last })\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn extend_log_ids<LID>(&mut self, new_log_id: Vec<LID>)\n    where LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>\n    {\n",
         "    pub(crate) fn extend_log_ids<LID>(&mut self, new_log_id: Vec<LID>)\n    where LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>\n        requires\n            self.log_ids.wf(), new_log_id.len() > 0 ==> match self.log_ids.last_spec() { None => true, Some(l) => l.index < crate::ports::openraft::log_id::log_id_of(new_log_id[0]).index },\n            forall|i: int, j: int| #![trigger new_log_id[i], new_log_id[j]] 0 < i < new_log_id.len() && j == i - 1 ==> crate::ports::openraft::log_id::log_id_of(new_log_id[j]).index < crate::ports::openraft::log_id::log_id_of(new_log_id[i]).index,\n            new_log_id.len() > 0 ==> match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_log_id[0]), &l) == Some(core::cmp::Ordering::Greater) },\n            forall|i: int, j: int| #![trigger new_log_id[i], new_log_id[j]] 0 < i < new_log_id.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_log_id[i]), &crate::ports::openraft::log_id::log_id_of(new_log_id[j])) == Some(core::cmp::Ordering::Greater),\n        ensures self.log_ids.wf(), self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.purge_upto == old(self).purge_upto, self.snapshot_meta == old(self).snapshot_meta\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn purge_log(&mut self, upto: &LogIdOf) {\n",
         "    pub(crate) fn purge_log(&mut self, upto: &LogIdOf)\n        requires upto.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.log_ids.last_spec()) ==> match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(upto, &l) == Some(core::cmp::Ordering::Greater) },\n        ensures self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto,\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn new_leader(&mut self) -> Leader<LeaderQuorumSet> {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn new_leader(&mut self) -> (r: Leader<LeaderQuorumSet>)\n        requires self.log_ids.wf(), match self.log_ids.last_spec() { None => true, Some(l) => <CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.data.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },\n        ensures *self == *old(self), r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.data.leader_id, r.last_log_id == self.log_ids.last_spec()\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        # the `&mut` accessors have no expressible contract (as the handler borrow, TO3): the field is named
        ("            self.log_progress_mut().accept(accepted);\n", "            self.io_state.log_progress.accept(accepted);\n", L_T3),
        ("            self.apply_progress_mut().accept(committed.clone().unwrap_glue());\n", "            self.io_state.apply_progress.accept(committed.clone().unwrap_glue());\n", L_T3),
        ("        self.io_state_mut().cluster_committed.try_update(cluster_committed.clone()).ok();\n", "        self.io_state.cluster_committed.try_update(cluster_committed.clone()).ok();\n", L_T3),
        # the accepted-IO monotonicity (the original's run-time check): a precondition
        ("    pub(crate) fn accept_log_io(&mut self, accepted: IOId) -> Option<IOId> {\n",
         "    pub(crate) fn accept_log_io(&mut self, accepted: IOId) -> Option<IOId>\n        requires " + G + "io_vote_le(self.io_state.log_progress.accepted, accepted),\n        ensures\n            self.io_state.log_progress.accepted is Some,\n            self.io_state.log_progress.accepted == Some(accepted) || self.io_state.log_progress.accepted == old(self).io_state.log_progress.accepted,\n            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.membership_state == old(self).membership_state,\n            self.io_state.apply_progress == old(self).io_state.apply_progress, self.io_state.snapshot == old(self).io_state.snapshot,\n    {\n", L_SPEC),
        ("            crate::ports::openraft::shims::verus_glue::assert!(\n                Some(new_vote.as_ref_vote()) >= current_vote.as_ref().map(|x| x.as_ref_vote()),\n",
         "            crate::ports::openraft::shims::verus_glue::assert!(\n                (match current_vote.as_ref() { None => true, Some(x) => new_vote.as_ref_vote() >= x.as_ref_vote() }),\n", L_T3),
        ("        if Some(&accepted) > curr_accepted.as_ref() {\n",
         "        proof { if let Some(c) = curr_accepted { " + G + "lemma_io_id_order(c, accepted); } }   // [O3] `>` gives the cursor rule\n        if Some(&accepted) > curr_accepted.as_ref() {\n", L_SPEC),
        ("        if committed.as_ref() > self.local_committed() {\n",
         "        proof { if let (Some(a), Some(c)) = (self.io_state.apply_progress.accepted, *committed) { " + G + "lemma_log_id_order(a, c); } }   // [O3]\n        if committed.as_ref() > self.local_committed() {\n", L_SPEC),
        ("    pub fn local_committed(&self) -> Option<&LogIdOf> {\n", "    pub fn local_committed(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.io_state.apply_progress.accepted == Some(*x), None => self.io_state.apply_progress.accepted is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn accepted_log_io(&self) -> Option<&IOId> {\n", "    pub(crate) fn accepted_log_io(&self) -> (r: Option<&IOId>)\n        ensures match r { Some(x) => self.io_state.log_progress.accepted == Some(*x), None => self.io_state.log_progress.accepted is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn log_progress(&self) -> &IOProgress<IOId> {\n", "    pub(crate) fn log_progress(&self) -> (r: &IOProgress<IOId>)\n        ensures *r == self.io_state.log_progress,\n    {\n", L_SPEC),
        ("    pub(crate) fn apply_progress(&self) -> &IOProgress<LogIdOf> {\n", "    pub(crate) fn apply_progress(&self) -> (r: &IOProgress<LogIdOf>)\n        ensures *r == self.io_state.apply_progress,\n    {\n", L_SPEC),
        ("    pub(crate) fn io_state(&self) -> &IOState {\n", "    pub(crate) fn io_state(&self) -> (r: &IOState)\n        ensures *r == self.io_state,\n    {\n", L_SPEC),
        # the log-state reader's spec functions
        ("    fn last_log_id(&self) -> Option<&LogIdOf> {\n        self.log_ids.last()\n",
         "    open spec fn last_log_id_spec(&self) -> Option<LogIdOf> { self.log_ids.last_spec() }\n\n    fn last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None },\n    {\n        self.log_ids.last()\n", L_SPEC),
    ],
    ("openraft", "raft_state/log_state_reader.rs"): [
        ("    fn io_applied(&self) -> Option<&LogId<CLID>>;\n", "    spec fn io_applied_spec(&self) -> Option<LogId<CLID>>;\n\n    fn io_applied(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.io_applied_spec() == Some(*x), None => self.io_applied_spec() is None };\n", L_SPEC),
        ("    fn io_snapshot_last_log_id(&self) -> Option<&LogId<CLID>>;\n", "    spec fn io_snapshot_last_log_id_spec(&self) -> Option<LogId<CLID>>;\n\n    fn io_snapshot_last_log_id(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.io_snapshot_last_log_id_spec() == Some(*x), None => self.io_snapshot_last_log_id_spec() is None };\n", L_SPEC),
        ("    fn io_purged(&self) -> Option<&LogId<CLID>>;\n", "    spec fn io_purged_spec(&self) -> Option<LogId<CLID>>;\n\n    fn io_purged(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.io_purged_spec() == Some(*x), None => self.io_purged_spec() is None };\n", L_SPEC),
        ("    fn snapshot_last_log_id(&self) -> Option<&LogId<CLID>>;\n", "    spec fn snapshot_last_log_id_spec(&self) -> Option<LogId<CLID>>;\n\n    fn snapshot_last_log_id(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.snapshot_last_log_id_spec() == Some(*x), None => self.snapshot_last_log_id_spec() is None };\n", L_SPEC),
        ("    fn purge_upto(&self) -> Option<&LogId<CLID>>;\n", "    spec fn purge_upto_spec(&self) -> Option<LogId<CLID>>;\n\n    fn purge_upto(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.purge_upto_spec() == Some(*x), None => self.purge_upto_spec() is None };\n", L_SPEC),
        ("    fn last_purged_log_id(&self) -> Option<&LogId<CLID>>;\n", "    spec fn last_purged_log_id_spec(&self) -> Option<LogId<CLID>>;\n\n    fn last_purged_log_id(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.last_purged_log_id_spec() == Some(*x), None => self.last_purged_log_id_spec() is None };\n", L_SPEC),
        ("    fn committed(&self) -> Option<&LogId<CLID>>;\n",
         "    spec fn committed_spec(&self) -> Option<LogId<CLID>>;\n\n    fn committed(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.committed_spec() == Some(*x), None => self.committed_spec() is None };\n", L_SPEC),
        ("    fn has_log_id(&self, log_id: impl RaftLogId<CommittedLeaderId = CLID>) -> bool {\n",
         "    fn has_log_id(&self, log_id: impl RaftLogId<CommittedLeaderId = CLID>) -> bool\n        requires\n            " + G + "clid_ok::<CLID>(),\n            // [B row, S4] an id below the local commit index is at most the committed id (the committed prefix is in every log)\n            log_id.index_spec() < <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.committed_spec()) ==> <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(crate::ports::openraft::log_id::log_id_of(log_id)), &self.committed_spec()) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),\n    {\n", L_SPEC),
        ("    fn last_log_id(&self) -> Option<&LogId<CLID>>;\n",
         "    /// [O3] the last log id in specifications\n    spec fn last_log_id_spec(&self) -> Option<LogId<CLID>>;\n\n    fn last_log_id(&self) -> (r: Option<&LogId<CLID>>)\n        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None };\n", L_SPEC),
    ],
    ("quorum-set", "progress/vec_progress.rs"): [
        ("    pub fn voter_count(&self) -> usize {\n", "    pub fn voter_count(&self) -> (r: usize)\n        ensures r == self.voter_count,\n    {\n", L_SPEC),
        ("    pub fn try_get(&self, id: &Entry::Id) -> Option<&Entry> {\n", "    pub fn try_get(&self, id: &Entry::Id) -> Option<&Entry>\n        requires " + G + "eq_is_structural::<Entry::Id>(),\n    {\n", L_SPEC),
        ("    pub fn is_voter(&self, id: &Entry::Id) -> Option<bool> {\n", "    pub fn is_voter(&self, id: &Entry::Id) -> Option<bool>\n        requires " + G + "eq_is_structural::<Entry::Id>(),\n    {\n", L_SPEC),
    ],
    ("openraft", "log_id/raft_log_id_ext.rs"): [
        ("    fn to_log_id(&self) -> LogId<Self::CommittedLeaderId> {\n",
         "    fn to_log_id(&self) -> (r: LogId<Self::CommittedLeaderId>)\n        ensures r == crate::ports::openraft::log_id::log_id_of(*self),\n    {\n", L_SPEC),
        ("    fn to_ref(&self) -> RefLogId<'_, Self::CommittedLeaderId> {\n",
         "    fn to_ref(&self) -> (r: RefLogId<'_, Self::CommittedLeaderId>)\n        ensures *r.leader_id == self.leader_id_spec(), r.index == self.index_spec(),\n    {\n", L_SPEC),
    ],
    ("openraft", "raft/linearizable_read/read_log_id.rs"): [
        ("    pub(crate) fn new(noop_log_id: LogIdOf, committed: Option<LogIdOf>) -> Self {\n",
         "    pub(crate) fn new(noop_log_id: LogIdOf, committed: Option<LogIdOf>) -> Self\n        requires match committed { None => true, Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == noop_log_id.leader_id },\n    {\n        proof { if let Some(c) = committed { " + G + "lemma_log_id_order(c, noop_log_id); } }\n", L_SPEC),
    ],
    ("openraft", "engine/handler/leader_handler/mod.rs"): [
        ("                crate::ports::openraft::shims::verus_glue::debug_assert!(\n                    membership_entry.is_none(),\n", "                proof { crate::ports::openraft::shims::verus_glue::boundary_row(17, membership_entry is None); }   // [O3, B row 17]\n                crate::ports::openraft::shims::verus_glue::debug_assert!(\n                    membership_entry.is_none(),\n", L_BROW),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(!period.is_zero());\n", "        crate::ports::openraft::shims::verus_glue::debug_assert_host!(!period.is_zero());   // [O3, K row 18] the probe interval is non-zero (configuration validation)\n", L_HOST),
        ("    pub(crate) fn is_lease_valid(&self) -> bool {\n", "    pub(crate) fn is_lease_valid(&self) -> bool\n        requires self.leader.wf(),\n        ensures *self.config == *old(self.config), *self.leader == *old(self.leader), *self.state == *old(self.state), *self.output == *old(self.output),\n    {\n", L_SPEC),
        ("    pub(crate) fn leader_append_entries(&mut self, payloads: Vec<PayloadOf>) -> Option<LeaderLogIds<CommittedLeaderIdOf>> {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn leader_append_entries(&mut self, payloads: Vec<PayloadOf>) -> Option<LeaderLogIds<CommittedLeaderIdOf>>\n        requires\n            self.leader.wf(), self.leader.transfer_to is None,\n            // [Engine invariant] the leader's next id continues the log; its vote is at least the accepted io's\n            self.state.append_ok(crate::ports::openraft::log_id::LogId { leader_id: crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.leader.committed_vote.leader_id), index: <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.leader.last_log_id) }),\n            self.state.accept_vote_ok(self.leader.committed_vote),\n            self.state.wf(), self.leader.last_log_id == self.state.log_ids.last_spec(), self.leader.committed_vote.leader_id == self.state.vote.data.leader_id, self.state.vote.data.committed,\n            <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.leader.last_log_id) as int + payloads.len() as int <= u64::MAX as int,   // [K row] the appended batch fits below u64::MAX\n        ensures self.state.vote == old(self.state).vote, *self.config == *old(self.config), self.state.wf(), self.leader.last_log_id == self.state.log_ids.last_spec(), self.leader.committed_vote == old(self.leader).committed_vote, self.leader.wf(), self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id, self.state.io_state.apply_progress == old(self.state).io_state.apply_progress\n    {\n        proof { reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; " + G + "lemma_ref_vote_refl(self.leader.committed_vote.leader_id, true); }\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn send_heartbeat(&mut self, bypass_min_interval: bool) -> bool {\n", "    pub(crate) fn send_heartbeat(&mut self, bypass_min_interval: bool) -> bool\n        requires self.leader.wf(),\n        ensures *self.config == *old(self.config), *self.leader == *old(self.leader), *self.state == *old(self.state),\n    {\n", L_SPEC),
        ("    fn heartbeat_is_allowed(&self, now: InstantOf) -> bool {\n", "    fn heartbeat_is_allowed(&self, now: InstantOf) -> bool\n        requires self.leader.wf(),\n        ensures *self.config == *old(self.config), *self.leader == *old(self.leader), *self.state == *old(self.state), *self.output == *old(self.output),\n    {\n", L_SPEC),
        ("    fn quorum_activity_age(&self, now: InstantOf) -> Option<Duration> {\n", "    fn quorum_activity_age(&self, now: InstantOf) -> Option<Duration>\n        requires self.leader.wf(),\n        ensures *self.config == *old(self.config), *self.leader == *old(self.leader), *self.state == *old(self.state), *self.output == *old(self.output),\n    {\n", L_SPEC),
        # [B row] the committed id, when above the leader's noop id, is one of this leader's own entries
        # (the handler text is still in its `&mut self` form here: TO3 rewrites the fields afterwards)
        ("    pub(crate) fn get_read_log_id(&self) -> ReadLogId {\n",
         "    pub(crate) fn get_read_log_id(&self) -> ReadLogId\n        requires match self.state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &self.leader.noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == self.leader.noop_log_id.leader_id },\n        ensures *self.config == *old(self.config), *self.leader == *old(self.leader), *self.state == *old(self.state), *self.output == *old(self.output),\n    {\n", L_SPEC),
    ],
    ("openraft", "membership/membership.rs"): [
        ("    pub(crate) fn contains(&self, node_id: &NID) -> bool {\n        self.nodes.contains_key(node_id)\n", "    /// [O3] membership in specifications\n    pub open spec fn contains_spec(&self, id: NID) -> bool { self.nodes@.contains_key(id) }\n\n    pub(crate) fn contains(&self, node_id: &NID) -> (r: bool)\n        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.contains_spec(*node_id),\n    {\n        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }\n        self.nodes.contains_key(node_id)\n", L_SPEC),
        ("    pub(crate) fn is_voter(&self, node_id: &NID) -> bool {\n        for c in self.configs.iter() {\n            if c.contains(node_id) {\n                return true;\n            }\n        }\n        false\n",
         "    pub(crate) fn is_voter(&self, node_id: &NID) -> (r: bool)\n        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.is_voter_spec(*node_id),\n    {\n        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }\n        // [O3, T3] the iterator loop as an index loop, so that the position carries the invariant\n        for i in 0..self.configs.len()\n            invariant vstd::laws_cmp::obeys_cmp::<NID>() ==> forall|j: int| 0 <= j < i ==> !(#[trigger] self.configs[j]@.contains(*node_id)),\n        {\n            if self.configs[i].contains(node_id) {\n                return true;\n            }\n        }\n        false\n", L_T3),
        ("    pub(crate) fn change(self, change: ChangeMembers<NID, N>, retain: bool) -> Result<Self, MembershipError<NID>> {\n",
         "    pub(crate) fn change(self, change: ChangeMembers<NID, N>, retain: bool) -> Result<Self, MembershipError<NID>>\n        requires self.configs.len() > 0,   // [K row] a membership has at least one configuration (openraft's `Validate`)\n    {\n", L_SPEC),
        ("    fn compute_target_membership(self, change: ChangeMembers<NID, N>) -> Membership<NID, N> {\n",
         "    fn compute_target_membership(self, change: ChangeMembers<NID, N>) -> (r: Membership<NID, N>)\n        requires self.configs.len() > 0,\n        ensures r.configs.len() > 0,\n    {\n", L_SPEC),
        ("            ChangeMembers::Batch(batch) => {\n                // Each nested change already updated `configs` as needed.\n                for change in batch {\n                    this = this.compute_target_membership(change);\n",
         "            ChangeMembers::Batch(batch) => {\n                // Each nested change already updated `configs` as needed.\n                for change in batch\n                    invariant this.configs.len() > 0,\n                {\n                    this = this.compute_target_membership(change);\n", L_SPEC),
        ("#[derive(Clone, Debug, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct Membership<NID, N>\n",
         "#[derive(Debug, PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct Membership<NID, N>\n", L_T16),
    ],
    ("openraft", "raft_state/membership_state/mod.rs"): [
        ("    pub(crate) fn contains(&self, id: &NID) -> bool {\n        self.effective.membership().contains(id)\n", "    pub open spec fn contains_spec(&self, id: NID) -> bool { (*self.effective).membership.contains_spec(id) }\n\n    pub(crate) fn contains(&self, id: &NID) -> (r: bool)\n        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.contains_spec(*id),\n    {\n        self.effective.membership().contains(id)\n", L_SPEC),
        ("    pub(crate) fn next_membership(\n        &self,\n        change: ChangeMembers<NID, N>,\n        retain: bool,\n    ) -> Result<Membership<NID, N>, ChangeMembershipError<CLID, NID>> {\n",
         "    pub(crate) fn next_membership(\n        &self,\n        change: ChangeMembers<NID, N>,\n        retain: bool,\n    ) -> Result<Membership<NID, N>, ChangeMembershipError<CLID, NID>>\n        requires (*self.effective).membership.configs.len() > 0,   // [K row] a membership has at least one configuration\n    {\n", L_SPEC),
        ("    pub fn committed(&self) -> &Arc<StoredMembership<CLID, NID, N>> {\n", "    pub fn committed(&self) -> (r: &Arc<StoredMembership<CLID, NID, N>>)\n        ensures **r == *self.committed,\n    {\n", L_SPEC),
        ("    pub fn effective(&self) -> &Arc<StoredMembership<CLID, NID, N>> {\n", "    pub fn effective(&self) -> (r: &Arc<StoredMembership<CLID, NID, N>>)\n        ensures **r == *self.effective,\n    {\n", L_SPEC),
        ("    pub(crate) fn commit(&mut self, committed_log_id: &Option<LogId<CLID>>) {\n",
         "    pub(crate) fn commit(&mut self, committed_log_id: &Option<LogId<CLID>>)\n        requires\n            " + G + "clid_ok::<CLID>(),\n            // [B row] a committed id at or above the effective membership's id is at or above its index (the log is term-monotone)\n            <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(committed_log_id, &(*self.effective).log_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)\n                && <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(*self.committed).log_id, &(*self.effective).log_id) == Some(core::cmp::Ordering::Less)\n                ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(committed_log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n    {\n", L_SPEC),
        ("    pub(crate) fn append(&mut self, m: Arc<StoredMembership<CLID, NID, N>>) {\n",
         "    pub(crate) fn append(&mut self, m: Arc<StoredMembership<CLID, NID, N>>)\n        requires\n            " + G + "clid_ok::<CLID>(),\n            // [B row] a new membership entry lies above the effective one (in the log-id order and by index)\n            <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(*m).log_id, &(*self.effective).log_id) == Some(core::cmp::Ordering::Greater),\n            <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*m).log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) == Some(core::cmp::Ordering::Greater),\n    {\n", L_SPEC),
        ("    pub(crate) fn truncate(&mut self, since: u64) -> Option<Arc<StoredMembership<CLID, NID, N>>> {\n",
         "    pub(crate) fn truncate(&mut self, since: u64) -> Option<Arc<StoredMembership<CLID, NID, N>>>\n        requires\n            " + G + "clid_ok::<CLID>(),\n            // [B row] the committed membership is never truncated\n            since >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.committed).log_id),\n    {\n", L_SPEC),
        ("        membership_snapshot: Arc<StoredMembership<CLID, NID, N>>,\n        snapshot_last_log_index: u64,\n    ) {\n",
         "        membership_snapshot: Arc<StoredMembership<CLID, NID, N>>,\n        snapshot_last_log_index: u64,\n    )\n        requires\n            " + G + "clid_ok::<CLID>(),\n            // [B row] the same log id carries the same membership (log matching)\n            (*membership_snapshot).log_id == (*self.committed).log_id ==> (*membership_snapshot).membership == (*self.committed).membership,\n    {\n", L_SPEC),
    ],
    ("openraft", "membership/stored_membership.rs"): [
        ("    pub(crate) fn is_voter(&self, nid: &NID) -> bool {\n        self.membership.is_voter(nid)\n", "    pub(crate) fn is_voter(&self, nid: &NID) -> (r: bool)\n        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.membership.is_voter_spec(*nid),\n    {\n        self.membership.is_voter(nid)\n", L_SPEC),
        ("    pub fn log_id(&self) -> &Option<LogId<CLID>> {\n", "    pub fn log_id(&self) -> (r: &Option<LogId<CLID>>)\n        ensures *r == self.log_id,\n    {\n", L_SPEC),
        ("    pub fn membership(&self) -> &Membership<NID, N> {\n", "    pub fn membership(&self) -> (r: &Membership<NID, N>)\n        ensures *r == self.membership,\n    {\n", L_SPEC),
    ],
    ("openraft", "entry/raft_entry.rs"): [
        ("    fn new(log_id: LogId<Self::CommittedLeaderId>, payload: Self::Payload) -> Self where Self: Sized;\n", "    fn new(log_id: LogId<Self::CommittedLeaderId>, payload: Self::Payload) -> (r: Self) where Self: Sized\n        ensures <Self as RaftEntry>::log_id_spec(&r) == log_id;\n", L_SPEC),
        ("    fn log_id_parts(&self) -> (&Self::CommittedLeaderId, u64);\n",
         "    /// [O3] the entry's log id in specifications\n    spec fn log_id_spec(&self) -> LogId<Self::CommittedLeaderId>;\n\n    fn log_id_parts(&self) -> (r: (&Self::CommittedLeaderId, u64))\n        ensures *r.0 == <Self as RaftEntry>::log_id_spec(self).leader_id, r.1 == <Self as RaftEntry>::log_id_spec(self).index;\n", L_SPEC),
        ("    fn log_id(&self) -> LogId<Self::CommittedLeaderId>\n    where Self: Final {\n        let (leader_id, index) = self.log_id_parts();\n        LogId::new(leader_id.clone(), index)\n",
         "    fn log_id(&self) -> (r: LogId<Self::CommittedLeaderId>)\n    where Self: Final\n        ensures r == <Self as RaftEntry>::log_id_spec(self),\n    {\n        let (leader_id, index) = self.log_id_parts();\n        LogId::new(*leader_id, index)\n", L_T3),
        ("    fn index(&self) -> u64\n    where Self: Final {\n", "    fn index(&self) -> (r: u64)\n    where Self: Final\n        ensures r == <Self as RaftEntry>::log_id_spec(self).index,\n    {\n", L_SPEC),
    ],
    ("openraft", "entry/raft_entry_ext.rs"): [
        ("    fn ref_log_id(&self) -> RefLogId<'_, Self::CommittedLeaderId> {\n", "    fn ref_log_id(&self) -> (r: RefLogId<'_, Self::CommittedLeaderId>)\n        ensures *r.leader_id == self.log_id_spec().leader_id, r.index == self.log_id_spec().index,\n    {\n", L_SPEC),
    ],
    ("openraft", "entry/entry.rs"): [
        ("    type Payload = P;\n\n    fn new(log_id: LogId<CLID>, payload: P) -> Self {\n        Self { log_id, payload }\n",
         "    type Payload = P;\n\n    open spec fn log_id_spec(&self) -> LogId<CLID> { self.log_id }\n\n    fn new(log_id: LogId<CLID>, payload: P) -> (r: Self)\n        ensures r.log_id_spec() == log_id,\n    {\n        Self { log_id, payload }\n", L_SPEC),
        ("    fn log_id_parts(&self) -> (&CLID, u64) {\n        (&self.log_id.leader_id, self.log_id.index)\n",
         "    fn log_id_parts(&self) -> (r: (&CLID, u64))\n        ensures *r.0 == self.log_id_spec().leader_id, r.1 == self.log_id_spec().index,\n    {\n        (&self.log_id.leader_id, self.log_id.index)\n", L_SPEC),
    ],
    ("openraft", "engine/handler/following_handler/mod.rs"): [
        ("        let prev_accepted = self.state.accept_log_io(IOId::new_log_io(self.leader_vote.clone(), last_log_id.clone()));\n", "        let prev_accepted = self.state.accept_log_io(IOId::new_log_io(self.leader_vote.clone(), last_log_id.clone()));\n        proof { assert(self.state.wf()) by { reveal(RaftState::wf); " + G + "lemma_ref_vote_refl(self.state.vote.data.leader_id, true); } }   // [O3] the accepted io is the leader's (the current committed vote)\n", L_SPEC),
        ("        self.state.extend_log_ids(ref_log_ids);\n", "        proof { assert(self.state.log_ids.wf()) by { reveal(RaftState::wf); } }   // [O3] the list part of the state's invariant\n        self.state.extend_log_ids(ref_log_ids);\n", L_SPEC),
        ("        let changed = self.state.membership_state.truncate(since);\n        if let Some(_c) = changed {\n            self.server_state_handler().update_server_state_if_changed();\n        }\n    }\n", "        let changed = self.state.membership_state.truncate(since);\n        proof { assert(self.state.wf()) by { reveal(RaftState::wf); } }   // [O3] the membership is not part of the state's invariant\n        if let Some(_c) = changed {\n            self.server_state_handler().update_server_state_if_changed();\n        }\n    }\n", L_SPEC),
        ("            self.truncate_logs(entries[since].index());\n\n            let entries = entries.split_off(since);\n            self.do_append_entries(entries);\n", "            proof { crate::ports::openraft::shims::verus_glue::boundary_row(25, entries[since as int].log_id_spec().index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.purged) && entries[since as int].log_id_spec().index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.state.membership_state.committed).log_id)); }   // [O3, B row 25] a conflicting entry lies above the purged prefix and the committed membership (S4)\n            self.truncate_logs(entries[since].index());\n\n            let entries = entries.split_off(since);\n            proof { crate::ports::openraft::shims::verus_glue::boundary_row(26, entries.len() > 0 && entries[0].log_id_spec().index < u64::MAX && entries[0].log_id_spec().index == <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.last_spec()) && self.state.append_ok(entries[0].log_id_spec()) && (forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater)) && (forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1) && (forall|i: int| 0 <= i < entries.len() ==> <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] entries[i]).log_id_spec()), &(*self.state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater) && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec().index), &<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater))); }   // [O3, B row 26] the batch after the conflict point continues the truncated log\n            self.do_append_entries(entries);\n", L_BROW),
        ("        self.state.log_ids.truncate(since);\n", "        self.state.log_ids.truncate(since);\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(27, self.state.wf()); }   // [O3, S row 27] truncating the log keeps the state invariant (the new last id is an earlier key's leader at a lower index; proved with O4's log view)\n", L_BROW),
        ("            self.state.membership_state.append(Arc::new(m));\n", "            proof { crate::ports::openraft::shims::verus_glue::boundary_row(4, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&m.log_id, &(*self.state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater) && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&m.log_id), &<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater)); }   // [O3, B row 4]\n            self.state.membership_state.append(Arc::new(m));\n", L_BROW),
        ("            self.truncate_logs(self.state.local_committed().next_index());\n", "            let since = self.state.local_committed().next_index();   // [O3, T3] the argument named for the boundary row\n            proof { crate::ports::openraft::shims::verus_glue::boundary_row(5, since >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.purged) && since >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.state.membership_state.committed).log_id)); }   // [O3, B row 5]\n            self.truncate_logs(since);\n", L_T3),
        ("        self.state.accept_log_io(log_io_id.to_io_id());\n", "        let io_id = log_io_id.to_io_id();   // [O3, T3] the argument named for the boundary row\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(6, crate::ports::openraft::shims::verus_glue::io_vote_le(self.state.io_state.log_progress.accepted, io_id)); }   // [O3, B row 6]\n        self.state.accept_log_io(io_id);\n", L_T3),
        ("        self.state.apply_progress_mut().accept(snap_last_log_id.clone());\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(7, crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(self.state.io_state.apply_progress.accepted, snap_last_log_id) && crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(self.state.io_state.snapshot.accepted, snap_last_log_id)); }   // [O3, B row 7]\n        self.state.apply_progress_mut().accept(snap_last_log_id.clone());\n", L_BROW),
        ("        self.membership_install_snapshot(meta.last_membership.clone(), snap_last_log_id.index());\n", "        let last_membership = meta.last_membership.clone();   // [O3, T3] the argument named for the boundary row\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(8, last_membership.log_id == (&*self.state.membership_state.committed).log_id ==> &last_membership.membership == &(&*self.state.membership_state.committed).membership); }   // [O3, B row 8]\n        self.membership_install_snapshot(last_membership, snap_last_log_id.index());\n", L_T3),
        ("        self.state.apply_progress_mut().accept(snap_last_log_id.clone());\n        self.state.snapshot_progress_mut().accept(snap_last_log_id.clone());\n", "        self.state.io_state.apply_progress.accept(snap_last_log_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named\n        self.state.io_state.snapshot.accept(snap_last_log_id.clone());\n", L_T3),
        ("    pub(crate) fn do_append_entries(&mut self, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)\n        requires entries.len() > 0,\n    {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn do_append_entries(&mut self, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)\n        requires\n            entries.len() > 0, self.state.wf(), entries[0].log_id_spec().index < u64::MAX,   // [K row] the log index does not saturate (the request's row)\n            // [B row] the batch continues the local log: consecutive after it, ascending, every entry above the effective membership entry\n            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1,\n            entries[0].log_id_spec().index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.last_spec()),\n            self.state.append_ok(entries[0].log_id_spec()),\n            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),\n            forall|i: int| 0 <= i < entries.len() ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] entries[i]).log_id_spec()), &(*self.state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater)\n                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec().index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater),\n        ensures self.state.io_state == old(self.state).io_state, self.state.vote == old(self.state).vote, *self.config == *old(self.config),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("        let mut ref_log_ids = Vec::new();\n        for ent in entries.iter() {\n            ref_log_ids.push(ent.ref_log_id());\n        }\n",
         "        let mut ref_log_ids = Vec::new();\n        for i in 0..entries.len()\n            invariant ref_log_ids.len() == i, forall|j: int| 0 <= j < i ==> crate::ports::openraft::log_id::log_id_of(#[trigger] ref_log_ids[j]) == entries[j].log_id_spec(),\n        {\n            ref_log_ids.push(entries[i].ref_log_id());\n        }\n", L_T3),
        ("    fn truncate_logs(&mut self, since: u64) {\n",
         "    fn truncate_logs(&mut self, since: u64)\n        requires\n            self.state.wf(),\n            // [B row] a truncation point lies above the purged prefix and above the committed membership entry\n            since >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.purged),\n            since >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.state.membership_state.committed).log_id),\n        ensures self.state.vote == old(self.state).vote, self.state.io_state == old(self.state).io_state, *self.config == *old(self.config), self.state.wf(),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("        prev_log_id: Option<&LogIdOf>,\n    ) -> Result<(), RejectAppendEntries> {\n",
         "        prev_log_id: Option<&LogIdOf>,\n    ) -> (r: Result<(), RejectAppendEntries>)\n        requires self.state.wf(), match prev_log_id {\n            None => true,\n            // [B row, S4] a prev below the local commit index is at most the committed id; a conflicting prev lies above the purged prefix and the committed membership\n            Some(p) => (p.index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(*p), &self.state.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal))\n                && p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.purged)\n                && p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.state.membership_state.committed).log_id),\n        },\n        ensures r is Ok ==> (*self.state == *old(self.state) && *self.config == *old(self.config))\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn append_entries(&mut self, prev_log_id: Option<LogIdOf>, mut entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn append_entries(&mut self, prev_log_id: Option<LogIdOf>, mut entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)\n        requires\n            self.state.wf(), self.leader_vote.leader_id == self.state.vote.data.leader_id, self.state.vote.data.committed,\n            // [B row] the entries follow `prev` consecutively and ascend; the leader's vote is at least the accepted io's; a prev below the commit is at most the committed id (S4)\n            entries.len() > 0 ==> entries[0].log_id_spec().index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&prev_log_id),\n            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),\n            self.state.accept_vote_ok(*self.leader_vote),\n            forall|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).log_id_spec().index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec()), &self.state.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),\n        ensures self.state.io_state.log_progress.accepted is Some,\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    pub(crate) fn install_full_snapshot(&mut self, snapshot: SmSnapshotOf) -> Option<Condition> {\n",
         "    pub(crate) fn install_full_snapshot(&mut self, snapshot: SmSnapshotOf) -> Option<Condition>\n        requires\n            self.state.wf(),\n            // [B rows] the snapshot's last id is not beyond the installing leader's vote and lies above the local commit's index; the leader's vote is at least the accepted io's; the cursors do not go backwards; the same log id carries the same membership\n            match snapshot.meta.last_log_id { None => true, Some(s) =>\n                <crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s.leader_id, &crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.leader_vote.leader_id)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)\n                && (match self.state.io_state.apply_progress.accepted { None => true, Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s, &c) == Some(core::cmp::Ordering::Greater) ==> s.index > c.index })\n                && " + G + "cursor_le::<LogIdOf>(self.state.io_state.apply_progress.accepted, s)\n                && " + G + "cursor_le::<LogIdOf>(self.state.io_state.snapshot.accepted, s) },\n            self.state.accept_vote_ok(*self.leader_vote),\n            snapshot.meta.last_membership.log_id == (*self.state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*self.state.membership_state.committed).membership,\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    fn append_membership(&mut self, entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) {\n",
         "    fn append_membership(&mut self, entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry])\n        requires\n            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),\n            forall|i: int| 0 <= i < entries.len() ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] entries[i]).log_id_spec()), &(*self.state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater)\n                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec().index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater),\n        ensures self.state.io_state == old(self.state).io_state, self.state.vote == old(self.state).vote, *self.config == *old(self.config),\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
        ("    fn membership_install_snapshot(&mut self, membership: StoredMembershipOf, snapshot_last_log_index: u64) {\n",
         "    fn membership_install_snapshot(&mut self, membership: StoredMembershipOf, snapshot_last_log_index: u64)\n        requires membership.log_id == (*self.state.membership_state.committed).log_id ==> membership.membership == (*self.state.membership_state.committed).membership,\n    {\n        proof { " + G + "lemma_clid_ok_adv(); }\n", L_SPEC),
    ],
    ("openraft", "engine/handler/vote_handler/mod.rs"): [
        ("            self.become_following();\n", "            proof { crate::ports::openraft::shims::verus_glue::boundary_row(23, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.state.vote.data.leader_id) != self.config.id || !(*self.state.membership_state.effective).membership.is_voter_spec(self.config.id)); }   // [O3, B row 23]\n            self.become_following();\n", L_BROW),
        ("            self.state.vote.update(" + G + "now(), leader_lease, vote.clone());\n            self.state.accept_log_io(IOId::new(vote));\n",
         "            self.state.vote.update(" + G + "now(), leader_lease, vote.clone());\n            proof {   // [O3] the accepted IO's vote stays at most the (greater) new vote\n                assert(" + G + "io_vote_le(self.state.io_state.log_progress.accepted, IOId::of_vote_spec(*vote))) by {\n                    reveal(RaftState::wf);\n                    if let Some(acc) = self.state.io_state.log_progress.accepted { " + G + "lemma_ref_vote_le_trans(acc.io_vote_parts().0, acc.io_vote_parts().1, old(self.state).vote.data.leader_id, old(self.state).vote.data.committed, vote.leader_id, vote.committed); }\n                }\n            }\n            self.state.accept_log_io(IOId::new(vote));\n", L_SPEC),
        ("        self.update_internal_server_state();\n\n        Ok(())\n",
         "        proof {   // [O3] the invariant after the vote update: the accepted IO at most the vote (reflexive or carried), the log's last leader at most the vote (transitive)\n            assert(self.state.wf()) by {\n                reveal(RaftState::wf);\n                " + G + "lemma_ref_vote_refl(vote.leader_id, vote.committed);\n                " + G + "lemma_ref_vote_ge_leader(vote.leader_id, vote.committed, old(self.state).vote.data.leader_id, old(self.state).vote.data.committed);\n                if let Some(l) = self.state.log_ids.last_spec() { " + G + "lemma_leader_id_ge_trans(vote.leader_id, old(self.state).vote.data.leader_id, l.leader_id); }\n            }\n        }\n        self.update_internal_server_state();\n\n        Ok(())\n", L_SPEC),
        ("    pub(crate) fn update_internal_server_state(&mut self) {\n", "    pub(crate) fn update_internal_server_state(&mut self)\n        requires self.state.wf(), self.state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*self.leader, *self.state),\n        ensures\n            self.state.vote == old(self.state).vote,\n            !self.state.vote.data.committed ==> self.state.log_ids == old(self.state).log_ids,\n            " + RLI + "node_id_spec(&self.state.vote.data.leader_id) != self.config.id ==> (*self.leader) is None, *self.config == *old(self.config), self.state.is_leader_spec(self.config.id) ==> (*self.leader) is Some, self.state.wf(), (self.state.is_leader_spec(self.config.id) || !self.state.is_leading_spec(self.config.id)) ==> crate::ports::openraft::engine::Engine::leader_wf(*self.leader, *self.state), ((*self.leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(self.leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.state.vote.data.leader_id) != self.config.id ==> self.state.log_ids == old(self.state).log_ids, old(self.state).is_leading_spec(self.config.id) && !old(self.state).is_leader_spec(self.config.id) ==> (*self.leader == *old(self.leader) && *self.candidate == *old(self.candidate) && *self.pre_candidate == *old(self.pre_candidate) && *self.state == *old(self.state)), (old(self.state).is_leader_spec(self.config.id) && (*old(self.leader) matches Some(l) && l.committed_vote.leader_id == old(self.state).vote.data.leader_id)) ==> ((*self.leader) is Some && self.state.log_ids == old(self.state).log_ids && self.state.membership_state == old(self.state).membership_state), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&old(self.state).vote.data.leader_id) != self.config.id ==> (self.state.membership_state == old(self.state).membership_state && self.state.io_state == old(self.state).io_state),\n    {\n        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
        ("    pub(crate) fn become_leader(&mut self) {\n", "    pub(crate) fn become_leader(&mut self)\n        requires self.state.wf(), self.state.has_room(), self.state.vote.data.committed, crate::ports::openraft::engine::Engine::leader_shape(*self.leader, *self.state),\n        ensures self.state.vote == old(self.state).vote, *self.config == *old(self.config), (*self.leader) is Some, self.state.wf(), crate::ports::openraft::engine::Engine::leader_wf(*self.leader, *self.state), ((*self.leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(self.leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), (*old(self.leader) matches Some(l) && l.committed_vote.leader_id == old(self.state).vote.data.leader_id) ==> (self.state.log_ids == old(self.state).log_ids && self.state.membership_state == old(self.state).membership_state),\n    {\n        proof { reveal(RaftState::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; " + G + "lemma_clid_ok_adv(); " + G + "lemma_ref_vote_refl(self.state.vote.data.leader_id, self.state.vote.data.committed); }\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn update_vote(&mut self, vote: &VoteOf) -> Result<(), RejectVote> {\n",
         "    #[verifier::spinoff_prover]\n    pub(crate) fn update_vote(&mut self, vote: &VoteOf) -> (r: Result<(), RejectVote>)\n        requires self.state.wf(), self.state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*self.leader, *self.state),   // [K row] the log index does not saturate\n        ensures\n            r is Ok ==> self.state.vote.data == *vote,\n            r is Err ==> *self.state == *old(self.state),\n            r is Ok == " + G + "is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(self.state).vote.data.leader_id, old(self.state).vote.data.committed)),\n            r is Ok && !vote.committed ==> self.state.log_ids == old(self.state).log_ids,\n            r is Ok && " + RLI + "node_id_spec(&vote.leader_id) != self.config.id ==> (*self.leader) is None, *self.config == *old(self.config), r is Ok && self.state.is_leader_spec(self.config.id) ==> (*self.leader) is Some, r is Ok ==> self.state.wf(), r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id ==> self.state.log_ids == old(self.state).log_ids, r is Ok && (self.state.is_leader_spec(self.config.id) || !self.state.is_leading_spec(self.config.id)) ==> crate::ports::openraft::engine::Engine::leader_wf(*self.leader, *self.state) && ((*self.leader) matches Some(l) ==> ((*l).transfer_to is None || (*old(self.leader) matches Some(o) && (*l).transfer_to == (*o).transfer_to))), r is Err ==> *self.leader == *old(self.leader), r is Err ==> (*self.candidate == *old(self.candidate) && *self.pre_candidate == *old(self.pre_candidate)), (r is Ok && !vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == self.config.id && (old(self.state).membership_state.contains_spec(self.config.id) || (*old(self.state).membership_state.committed).membership.is_voter_spec(self.config.id))) ==> (*self.leader == *old(self.leader) && *self.candidate == *old(self.candidate) && *self.pre_candidate == *old(self.pre_candidate) && self.state.membership_state == old(self.state).membership_state && self.state.log_ids == old(self.state).log_ids && self.state.io_state.apply_progress == old(self.state).io_state.apply_progress), (r is Ok && vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == self.config.id && (old(self.state).membership_state.contains_spec(self.config.id) || (*old(self.state).membership_state.committed).membership.is_voter_spec(self.config.id)) && (*old(self.leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*self.leader) is Some && self.state.log_ids == old(self.state).log_ids && self.state.membership_state == old(self.state).membership_state && crate::ports::openraft::engine::Engine::leader_wf(*self.leader, *self.state)), (r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id) ==> (self.state.membership_state == old(self.state).membership_state && self.state.io_state.apply_progress == old(self.state).io_state.apply_progress && self.state.io_state.snapshot == old(self.state).io_state.snapshot),\n    {\n        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; " + G + "lemma_clid_ok_adv(); " + G + "lemma_ref_vote_order(vote.leader_id, vote.committed, self.state.vote.data.leader_id, self.state.vote.data.committed); }\n", L_SPEC),
        ("    pub(crate) fn become_following(&mut self) {\n",
         "    pub(crate) fn become_following(&mut self)\n        requires\n            self.state.wf(),\n            // [B row] the vote is not this node's, or this node is not a voter (openraft's own check)\n            crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.state.vote.data.leader_id) != self.config.id || !(*self.state.membership_state.effective).membership.is_voter_spec(self.config.id),\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, (*self.leader) is None, *self.config == *old(self.config), self.state.wf(), self.state.io_state == old(self.state).io_state,\n    {\n        proof { reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
    ],
    ("openraft", "engine/engine_impl.rs"): [
        ("        let mut fh = self.following_handler();\n\n        // The condition to satisfy before running other command that depends on the snapshot.\n", "        let mut fh = self.following_handler();\n        proof { assert(self.state.accept_vote_ok(leader_vote)) by { reveal(RaftState::wf); } }   // [O3] the accepted io is at most the (committed) vote\n\n        // The condition to satisfy before running other command that depends on the snapshot.\n", L_SPEC),
        ("        // No need to submit UpdateIOProgress command,\n        // IO progress is updated by the new blank log\n\n", "        // No need to submit UpdateIOProgress command,\n        // IO progress is updated by the new blank log\n        proof {   // [O3] the invariant after accepting the leader's io, and the append preconditions\n            assert(self.state.wf()) by { reveal(RaftState::wf); " + G + "lemma_ref_vote_refl(self.state.vote.data.leader_id, true); }\n            if self.leader is Some { Engine::lemma_leader_append_ok(*self.leader.unwrap(), self.state); }\n        }\n\n", L_SPEC),
        ("        self.vote_handler().update_vote(&new_vote).unwrap_glue();\n", "        proof { broadcast use vstd::laws_cmp::group_laws_cmp; " + G + "lemma_clid_ok_adv(); }   // [O3] the new term is greater: the vote is granted\n        self.vote_handler().update_vote(&new_vote).unwrap_glue();\n        proof { assert(Engine::candidate_wf(self.candidate, self.state, self.config.id)) by { reveal(RaftState::wf); } }   // [O3] the candidate holds the new vote\n", L_SPEC),
        ("        let quorum_granted = self.pre_candidate.as_mut().unwrap_glue().grant_by(&id);\n", "        let quorum_granted = match self.pre_candidate.as_mut() { Some(c) => c.grant_by(&id), None => { " + G + "unreachable!(\"the pre-candidate was just created\"); } };   // [O3, T3] the field's `as_mut` keeps the link (a returned `&mut` does not)\n", L_T3),
        ("            let quorum_granted = self.pre_candidate.as_mut().unwrap_glue().grant_by(&target);\n", "            let quorum_granted = match self.pre_candidate.as_mut() { Some(c) => c.grant_by(&target), None => { " + G + "unreachable!(\"checked above\"); } };   // [O3, T3] the field's `as_mut` keeps the link (a returned `&mut` does not)\n", L_T3),
        ("        let mut h = self.snapshot_handler();\n\n        let updated = h.update_snapshot(meta);\n", "        proof { assert(self.state.wf()) by { reveal(RaftState::wf); } }   // [O3] the snapshot flags leave the invariant's fields\n        let mut h = self.snapshot_handler();\n\n        let updated = h.update_snapshot(meta);\n", L_SPEC),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            leader.committed_vote_ref().as_ref_vote() >= self.state.vote_ref().as_ref_vote(),\n", "        proof { reveal(Engine::leader_wf); " + G + "lemma_ref_vote_refl(self.state.vote.data.leader_id, true); }   // [O3] the leader holds the state's committed vote\n        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            leader.committed_vote_ref().as_ref_vote() >= self.state.vote_ref().as_ref_vote(),\n", L_SPEC),
        ("        let _res = self.vote_handler().update_vote(&vote.clone().into_vote());\n", "        proof { broadcast use vstd::laws_cmp::group_laws_cmp; " + G + "lemma_clid_ok_adv(); }   // [O3] committing its own vote is granted\n        let _res = self.vote_handler().update_vote(&vote.clone().into_vote());\n", L_SPEC),
        ("        let log_id = self.state.get_log_id(index).unwrap_glue();\n", "        let log_id_opt = self.state.get_log_id(index);   // [O3, T3] the result named for the boundary row\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(19, log_id_opt is Some); }   // [O3, B row 19]\n        let log_id = log_id_opt.unwrap_glue();\n", L_T3),
        ("        self.log_handler().update_purge_upto(log_id);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(20, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.state.purge_upto, &Some(log_id)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)); }   // [O3, B row 20]\n        self.log_handler().update_purge_upto(log_id);\n", L_BROW),
        ("                crate::ports::openraft::shims::tracing::info!(\"a quorum would grant the vote; starting a real election\");\n                self.elect();\n", "                proof { crate::ports::openraft::shims::verus_glue::boundary_row(24, (self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id))); }   // [O3, B row 24]\n                crate::ports::openraft::shims::tracing::info!(\"a quorum would grant the vote; starting a real election\");\n                self.elect();\n", L_BROW),
        ("        self.state.accept_log_io(IOId::new_log_io(vote, last_log_id));\n\n        // No need to submit UpdateIOProgress command,\n",
         "        proof { assert(" + G + "io_vote_le(self.state.io_state.log_progress.accepted, IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: vote, log_id: last_log_id }))) by { reveal(RaftState::wf); } }   // [O3] from the state's invariant after the committed vote\n        self.state.accept_log_io(IOId::new_log_io(vote, last_log_id));\n\n        // No need to submit UpdateIOProgress command,\n", L_SPEC),
        ("        self.following_handler().do_append_entries(vec![entry]);\n", "        proof { assert(self.state.wf()) by { reveal(RaftState::wf); } }   // [O3] a fresh node: no accepted io, no log\n        self.following_handler().do_append_entries(vec![entry]);\n", L_SPEC),
        ("    pub(crate) fn set_greater_log(&mut self, log_id: Option<LogIdOf>) {\n", "    pub(crate) fn set_greater_log(&mut self, log_id: Option<LogIdOf>)\n        ensures self.state == old(self).state, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate == old(self).pre_candidate, self.config == old(self).config, self.output == old(self).output,\n    {\n", L_SPEC),
        ("    pub(crate) fn reset_greater_log(&mut self) {\n", "    pub(crate) fn reset_greater_log(&mut self)\n        ensures self.state == old(self).state, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate == old(self).pre_candidate, self.config == old(self).config, self.output == old(self).output,\n    {\n", L_SPEC),
        ("        let leader = self.establish_handler().establish(candidate);\n\n        // There may already be a Leader with higher vote\n        let Some(leader) = leader else { return };\n\n        let vote = leader.committed_vote_ref().clone();\n        let last_log_id = leader.last_log_id().cloned();\n",
         "        let established = self.establish_handler().establish(candidate);\n\n        // There may already be a Leader with higher vote\n        if !established { return }\n\n        // [O3, T3] the leader is read from the field (a returned `&mut` handle carries no contract in Verus)\n        let (vote, last_log_id) = match self.leader.as_ref() {\n            Some(l) => (l.committed_vote_ref().clone(), l.last_log_id().cloned()),\n            None => { crate::ports::openraft::shims::verus_glue::unreachable!(\"There is no leader, cannot handle replication\"); }\n        };\n", L_T3),
        ("        self.candidate.as_mut().unwrap_glue()\n    }\n", "    }\n", L_T3),
        ("        self.pre_candidate.as_mut().unwrap_glue()\n    }\n", "    }\n", L_T3),
        ("        let candidate = self.new_candidate(new_vote.clone());\n", "        self.new_candidate(new_vote.clone());\n        let candidate = self.candidate.as_ref().unwrap_glue();   // [O3, T3]\n", L_T3),
        ("        let pre_candidate = self.new_pre_candidate(pre_vote.clone());\n", "        self.new_pre_candidate(pre_vote.clone());\n        let pre_candidate = self.pre_candidate.as_ref().unwrap_glue();   // [O3, T3]\n", L_T3),
        ("        self.state.io_state_mut().set_building_snapshot(false);\n", "        self.state.io_state.set_building_snapshot(false);   // [O3, T3] a `&mut` accessor has no contract: the field is named\n", L_T3),
        ("            self.state.io_state_mut().snapshot.try_update_all(last_log_id);\n", "            self.state.io_state.snapshot.try_update_all(last_log_id);   // [O3, T3] a `&mut` accessor has no contract: the field is named\n", L_T3),
        ("    pub(crate) fn new_candidate(&mut self, vote: VoteOf) -> &mut Candidate<LeaderQuorumSet> {\n", "    pub(crate) fn new_candidate(&mut self, vote: VoteOf)   // [O3, T3] no `&mut` return (it has no contract): callers read `self.candidate`\n        ensures self.state == old(self).state, self.config == old(self).config, self.output == old(self).output, self.leader == old(self).leader, self.pre_candidate == old(self).pre_candidate, self.candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf(),\n    {\n", L_SPEC),
        ("    pub(crate) fn new_pre_candidate(&mut self, vote: VoteOf) -> &mut Candidate<LeaderQuorumSet> {\n", "    pub(crate) fn new_pre_candidate(&mut self, vote: VoteOf)   // [O3, T3] no `&mut` return (it has no contract): callers read `self.pre_candidate`\n        ensures self.state == old(self).state, self.config == old(self).config, self.output == old(self).output, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf(),\n    {\n", L_SPEC),
        ("                let uncommitted: VoteOf = self.state.vote.to_non_committed().into_vote();\n", "                let uncommitted: VoteOf = self.state.vote.data.to_non_committed().into_vote();   // [O3, T3] `Deref` is external\n", L_T3),
        ("        let new_term = self.state.vote.term().next();\n", "        let new_term = self.state.vote.data.term().next();   // [O3, T3] `Deref` is external\n", L_T3, 2),
        ("    pub(crate) fn startup(&mut self) {\n", "    pub(crate) fn startup(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn elect(&mut self) {\n", "    pub(crate) fn elect(&mut self)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)\n            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)\n        ensures self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
        ("    pub(crate) fn elect_by_leadership_transfer(&mut self) {\n", "    pub(crate) fn elect_by_leadership_transfer(&mut self)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)\n            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)\n        ensures self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
        ("    fn do_elect(&mut self, leadership_transfer: bool) {\n", "    #[verifier::spinoff_prover]\n    fn do_elect(&mut self, leadership_transfer: bool)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)\n            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)\n        ensures self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
        ("    pub(crate) fn pre_elect(&mut self) {\n", "    pub(crate) fn pre_elect(&mut self)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)\n            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)\n        ensures self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n", L_SPEC),
        ("    pub(crate) fn handle_vote_req(&mut self, req: VoteRequest) -> VoteResponse {\n", "    pub(crate) fn handle_vote_req(&mut self, req: VoteRequest) -> VoteResponse\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn handle_pre_vote_req(&mut self, req: VoteRequest) -> VoteResponse {\n", "    pub(crate) fn handle_pre_vote_req(&mut self, req: VoteRequest) -> VoteResponse\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn handle_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse) {\n", "    #[verifier::spinoff_prover]\n    pub(crate) fn handle_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn handle_pre_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse) {\n", "    #[verifier::spinoff_prover]\n    pub(crate) fn handle_pre_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n           \n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn handle_append_entries(&mut self, vote: &VoteOf, segment: LogSegment, tx: AppendEntriesTx) {\n", "    #[verifier::spinoff_prover]\n    pub(crate) fn handle_append_entries(&mut self, vote: &VoteOf, segment: LogSegment, tx: AppendEntriesTx)\n        requires self.wf(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("        vote: &VoteOf,\n        segment: LogSegment,\n    ) -> Result<Option<LogIdOf>, RejectAppendEntries> {\n", "        vote: &VoteOf,\n        segment: LogSegment,\n    ) -> (r: Result<Option<LogIdOf>, RejectAppendEntries>)\n        requires self.wf(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n        ensures r is Ok ==> self.state.io_state.log_progress.accepted is Some\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn append_entries(\n        &mut self,\n        vote: &VoteOf,\n", "    #[verifier::spinoff_prover]\n    pub(crate) fn append_entries(\n        &mut self,\n        vote: &VoteOf,\n", L_SPEC),
        ("        snapshot: SmSnapshotOf,\n        tx: OneshotSenderOf<SnapshotResponse>,\n    ) {\n", "        snapshot: SmSnapshotOf,\n        tx: OneshotSenderOf<SnapshotResponse>,\n    )\n        requires self.wf(), self.state.has_room(), Self::snapshot_request_ok(self.state, vote, snapshot), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] not this node's own vote\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn refresh_server_state(&mut self) {\n", "    pub(crate) fn refresh_server_state(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn on_building_snapshot_done(&mut self, meta: Option<SnapshotMetaOf>) {\n", "    pub(crate) fn on_building_snapshot_done(&mut self, meta: Option<SnapshotMetaOf>)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn try_purge_log(&mut self) {\n", "    pub(crate) fn try_purge_log(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn trigger_purge_log(&mut self, mut index: u64) {\n", "    pub(crate) fn trigger_purge_log(&mut self, mut index: u64)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn trigger_transfer_leader(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) {\n", "    pub(crate) fn trigger_transfer_leader(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    fn establish_leader(&mut self) {\n", "    #[verifier::spinoff_prover]\n    fn establish_leader(&mut self)\n        requires self.wf(), self.state.has_room(), self.candidate is Some,\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn initialize(&mut self, membership: Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) -> Result<(), InitializeError> {\n",
         "    pub(crate) fn initialize(&mut self, membership: Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) -> Result<(), InitializeError>\n        requires self.wf(), self.state.has_room(), self.leader is None, self.state.io_state.log_progress.accepted is None, (*self.state.membership_state.effective).log_id is None,   // [K2] one node initializes, before any leader, on a fresh store (no accepted io, no membership entry)\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n", L_SPEC),
        ("    pub(crate) fn leader_ref(&self) -> Option<&Leader<LeaderQuorumSet>> {\n", "    pub(crate) fn leader_ref(&self) -> (r: Option<&Leader<LeaderQuorumSet>>)\n        ensures r is Some == self.leader is Some, r is Some ==> *r.unwrap() == *self.leader.unwrap(),\n    {\n", L_SPEC),
        ("        let Some(candidate) = self.candidate_mut() else {\n", "        let Some(candidate) = self.candidate.as_mut() else {   // [O3, T3] the accessor named as its field (a `&mut` accessor has no contract)\n", L_T3),
        ("    pub(crate) fn replication_handler(&mut self) -> ReplicationHandler<'_> {\n", "    pub(crate) fn replication_handler(&mut self) -> ReplicationHandler<'_>\n        requires self.leader is Some,\n    {\n", L_SPEC),
        ("    pub(crate) fn try_leader_handler(&mut self) -> Result<LeaderHandler<'_>, ForwardToLeader> {\n", "    pub(crate) fn try_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle\n        requires Self::leader_wf(self.leader, self.state),\n        ensures *self == *old(self), r is Ok <==> self.leader is Some,\n    {\n", L_SPEC),
        ("        let leader = match self.leader.as_mut() {\n            None => {\n                crate::ports::openraft::shims::tracing::debug!(\"not a leader, server_state: {:?}\", self.state.server_state);\n", "        let leader = match self.leader.as_ref() {   // [TO4]\n            None => {\n                crate::ports::openraft::shims::tracing::debug!(\"not a leader, server_state: {:?}\", self.state.server_state);\n", L_T3),
        ("        Ok(LeaderHandler::new(\n            &mut self.config,\n            leader,\n            &mut self.state,\n            &mut self.output,\n        ))\n", "        Ok(())\n", L_T3),
        ("    fn check_initialize(&self) -> Result<(), NotAllowed> {\n", "    fn check_initialize(&self) -> (r: Result<(), NotAllowed>)\n        ensures r is Ok ==> self.state.log_ids.last_spec() is None,\n    {\n", L_SPEC),
    ],
    ("openraft", "entry/payload.rs"): [
        ("    fn get_membership(&self) -> Option<Membership<NID, N>> {\n", "    fn get_membership(&self) -> (r: Option<Membership<NID, N>>)\n        ensures r is Some == self is Membership,\n    {\n", L_SPEC),
    ],
    ("openraft", "engine/handler/server_state_handler/mod.rs"): [
        ("    pub(crate) fn update_server_state_if_changed(&mut self) {\n", "    pub(crate) fn update_server_state_if_changed(&mut self)\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
    ],
    ("openraft", "engine/handler/replication_handler/mod.rs"): [
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            self.state.server_state == ServerState::Leader,\n", "        proof { assert(vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>()) by { broadcast use vstd::laws_cmp::group_laws_cmp; } crate::ports::openraft::shims::verus_glue::boundary_row(9, self.state.server_state == ServerState::Leader && self.state.is_leader_spec(self.config.id)); }   // [O3, B row 9]\n        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            self.state.server_state == ServerState::Leader,\n", L_BROW),
        ("        self.state\n            .membership_state\n            .append(StoredMembershipOf::new_arc(Some(log_id.clone()), m.clone()));\n", "        let new_membership = StoredMembershipOf::new_arc(Some(log_id.clone()), m.clone());   // [O3, T3] the argument named for the boundary row\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(10, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(*new_membership).log_id, &(*self.state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater) && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*new_membership).log_id), &<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater)); }   // [O3, B row 10]\n        self.state\n            .membership_state\n            .append(new_membership);\n", L_T3),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == node_id);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(11, self.leader.progress.entries[index as int].id == node_id); }   // [O3, B row 11]\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == node_id);\n", L_BROW),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == target);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(11, self.leader.progress.entries[index as int].id == target); }   // [O3, B row 11]\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == target);\n", L_BROW),
        ("        let quorum_accepted = self.leader.progress.update_at(index, prev_progress);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(16, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&self.leader.progress.entries[index as int]), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)); }   // [O3, B row 16]\n        let quorum_accepted = self.leader.progress.update_at(index, prev_progress);\n", L_BROW),
        ("        self.leader.progress.reset_at(index, prev_progress);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(16, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&self.leader.progress.entries[index as int]), &prev_progress) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)); }   // [O3, B row 16]\n        self.leader.progress.reset_at(index, prev_progress);\n", L_BROW),
        ("        self.state.update_local_committed(&granted);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(12, self.state.commit_ok(granted)); }   // [O3, B row 12]\n        self.state.update_local_committed(&granted);\n", L_BROW),
        ("                let target_node = membership.get_node(&item.id).unwrap_glue().clone();\n", "                let target_node_ref = membership.get_node(&item.id);   // [O3, T3] the result named for the boundary row\n                proof { crate::ports::openraft::shims::verus_glue::boundary_row(13, target_node_ref is Some); }   // [O3, B row 13]\n                let target_node = target_node_ref.unwrap_glue().clone();\n", L_T3),
        ("                let t = item.next_send(self.state, MAX_ENTRIES_PER_PROBE);\n", "                proof { crate::ports::openraft::shims::verus_glue::boundary_row(14, item.data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.state.log_ids.last_spec())); }   // [O3, B row 14]\n                let t = item.next_send(self.state, MAX_ENTRIES_PER_PROBE);\n", L_BROW),
        ("                        Self::send_to_target(self.output, leader_vote, &target, inflight);\n", "                        proof { crate::ports::openraft::shims::verus_glue::boundary_row(15, !(*inflight is None)); }   // [O3, B row 15]\n                        Self::send_to_target(self.output, leader_vote, &target, inflight);\n", L_BROW),
        ("        self.state.io_state_mut().cluster_committed.try_update(committed).ok();\n", "        self.state.io_state.cluster_committed.try_update(committed).ok();   // [O3, T3] a `&mut` accessor has no contract: the field is named\n", L_T3),
        ("    pub(crate) fn try_purge_log(&mut self) {\n", "    pub(crate) fn try_purge_log(&mut self)\n        ensures self.state.vote == old(self.state).vote, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, *self.config == *old(self.config),\n    {\n", L_SPEC),
        ("        for idx in 0..n\n            invariant self.leader.progress.entries.len() == n,\n", "        for idx in 0..n\n            invariant self.leader.progress.entries.len() == n, self.leader.progress.voter_count == old(self.leader).progress.voter_count, self.leader.clock_progress == old(self.leader).clock_progress, self.leader.committed_vote == old(self.leader).committed_vote, self.leader.last_log_id == old(self.leader).last_log_id, self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id, self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, *self.config == *old(self.config),\n", L_SPEC, 2),
        ("    pub(crate) fn send_to_target(\n        output: &mut EngineOutput,\n        leader_vote: CommittedVoteOf,\n        target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId,\n        inflight: &Inflight,\n    ) {\n", "    pub(crate) fn send_to_target(\n        output: &mut EngineOutput,\n        leader_vote: CommittedVoteOf,\n        target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId,\n        inflight: &Inflight,\n    )\n        requires !(*inflight is None),   // [B row] `next_send` never hands out an empty inflight\n    {\n", L_SPEC),
        ("    pub(crate) fn append_membership(&mut self, log_id: &LogIdOf, m: &Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) {\n", "    pub(crate) fn append_membership(&mut self, log_id: &LogIdOf, m: &Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>)\n        requires self.leader.wf(),\n        ensures self.state.io_state == old(self.state).io_state, self.state.log_ids == old(self.state).log_ids, self.leader.wf(), self.leader.committed_vote == old(self.leader).committed_vote, self.leader.last_log_id == old(self.leader).last_log_id, self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id, self.state.vote == old(self.state).vote, *self.config == *old(self.config), old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn rebuild_progresses(&mut self) {\n", "    pub(crate) fn rebuild_progresses(&mut self)\n        ensures self.leader.wf(), self.leader.committed_vote == old(self.leader).committed_vote, self.leader.last_log_id == old(self.leader).last_log_id, self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id, *self.state == *old(self.state), *self.config == *old(self.config)\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn rebuild_replication_streams(&mut self, close_old: bool) {\n", "    pub(crate) fn rebuild_replication_streams(&mut self, close_old: bool)\n        requires self.leader.wf(),\n        ensures *self.state == *old(self.state), *self.config == *old(self.config), self.leader.wf(), self.leader.committed_vote == old(self.leader).committed_vote, self.leader.last_log_id == old(self.leader).last_log_id, self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id,\n    {\n", L_SPEC),
        ("    pub(crate) fn initiate_replication(&mut self) {\n", "    pub(crate) fn initiate_replication(&mut self)\n        requires self.leader.wf(),\n        ensures self.leader.wf(), self.leader.committed_vote == old(self.leader).committed_vote, self.leader.last_log_id == old(self.leader).last_log_id, self.leader.transfer_to == old(self.leader).transfer_to, self.leader.noop_log_id == old(self.leader).noop_log_id, self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, *self.config == *old(self.config),\n    {\n", L_SPEC),
        ("            self.state.server_state == ServerState::Leader,\n            \"Only leader is allowed to call update_effective_membership()\"\n", "            matches!(self.state.server_state, ServerState::Leader),   // [O3, T3] a structural match (the derived `==` has no specification)\n            \"Only leader is allowed to call update_effective_membership()\"\n", L_T3),
    ],
    ("openraft", "engine/handler/establish_handler/mod.rs"): [
        ("        candidate: Candidate<LeaderQuorumSet>,\n    ) -> Option<&'x mut Leader<LeaderQuorumSet>> {\n", "        candidate: Candidate<LeaderQuorumSet>,\n    ) -> (r: bool)   // [O3, T3] a returned `&mut` handle carries no contract (Verus): the caller re-fetches the leader from the field\n        requires\n            // [B row] the candidate holds this node's own uncommitted vote, at least its last log id's leader\n            " + RLI + "node_id_spec(&candidate.vote.leader_id) == self.config.id,\n            !candidate.vote.committed,\n            match candidate.last_log_id { None => true, Some(l) => " + G + "is_ge(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&" + RLI + "to_committed_spec(&candidate.vote.leader_id), &l.leader_id)) },\n        ensures\n            r ==> ((*self.leader) matches Some(l) && (*l).wf() && (*l).transfer_to is None && (*l).committed_vote.leader_id == candidate.vote.leader_id && (*l).last_log_id == candidate.last_log_id),\n            !r ==> *self.leader == *old(self.leader),\n            *self.config == *old(self.config),\n    {\n", L_SPEC),
        ("                return None;\n", "                return false;\n", L_T3),
        ("        match self.leader.as_mut() {\n            Some(x) => Some(&mut **x),\n            None => None,\n        }\n", "        true\n", L_T3),
    ],
    ("openraft", "engine/engine_output.rs"): [
        ("    pub(crate) fn postpone_command(&mut self, cmd: Command) -> Result<(), &'static str> {\n", "    pub(crate) fn postpone_command(&mut self, cmd: Command) -> Result<(), &'static str>\n        requires match cmd { Command::Respond { when, .. } => when is Some, _ => true },   // [B row] a Respond command is postponed only with a condition\n    {\n", L_SPEC),
    ],
    ("openraft", "engine/handler/snapshot_handler/mod.rs"): [
        ("        if self.state.io_state_mut().building_snapshot() {\n", "        if self.state.io_state.building_snapshot() {   // [O3, T3] a `&mut` accessor has no contract: the field is named\n", L_T3),
        ("    pub(crate) fn update_snapshot(&mut self, meta: SnapshotMetaOf) -> bool {\n", "    pub(crate) fn update_snapshot(&mut self, meta: SnapshotMetaOf) -> (r: bool)\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, self.state.purge_upto == old(self.state).purge_upto, r ==> self.state.snapshot_meta == meta, !r ==> *self.state == *old(self.state), old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn trigger_snapshot(&mut self) -> bool {\n", "    pub(crate) fn trigger_snapshot(&mut self) -> bool\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state.log_progress == old(self.state).io_state.log_progress, self.state.io_state.apply_progress == old(self.state).io_state.apply_progress, self.state.io_state.snapshot == old(self.state).io_state.snapshot, self.state.snapshot_meta == old(self.state).snapshot_meta, self.state.purge_upto == old(self.state).purge_upto, old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
    ],
    ("openraft", "raft_state/io_state.rs"): [
        ("    pub(crate) fn set_building_snapshot(&mut self, building: bool) {\n", "    pub(crate) fn set_building_snapshot(&mut self, building: bool)\n        ensures self.building_snapshot == building, self.log_progress == old(self).log_progress, self.apply_progress == old(self).apply_progress, self.snapshot == old(self).snapshot, self.cluster_committed == old(self).cluster_committed, self.purged == old(self).purged,\n    {\n", L_SPEC),
        ("    pub(crate) fn building_snapshot(&self) -> bool {\n", "    pub(crate) fn building_snapshot(&self) -> (r: bool)\n        ensures r == self.building_snapshot,\n    {\n", L_SPEC),
        ("    pub(crate) fn update_purged(&mut self, log_id: Option<LogIdOf>) {\n", "    pub(crate) fn update_purged(&mut self, log_id: Option<LogIdOf>)\n        ensures self.purged == log_id, self.log_progress == old(self).log_progress, self.apply_progress == old(self).apply_progress, self.snapshot == old(self).snapshot, self.cluster_committed == old(self).cluster_committed, self.building_snapshot == old(self).building_snapshot,\n    {\n", L_SPEC),
        ("    pub(crate) fn applied(&self) -> Option<&LogIdOf> {\n", "    pub(crate) fn applied(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.apply_progress.flushed == Some(*x), None => self.apply_progress.flushed is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn snapshot(&self) -> Option<&LogIdOf> {\n", "    pub(crate) fn snapshot(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.snapshot.flushed == Some(*x), None => self.snapshot.flushed is None },\n    {\n", L_SPEC),
        ("    pub(crate) fn purged(&self) -> Option<&LogIdOf> {\n", "    pub(crate) fn purged(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.purged == Some(*x), None => self.purged is None },\n    {\n", L_SPEC),
    ],
    ("openraft", "engine/handler/log_handler/mod.rs"): [
        ("        st.purge_log(&upto);\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(1, upto.index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st.log_ids.last_spec()) ==> match st.log_ids.last_spec() { None => true, Some(l) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&upto, &l) == Some(core::cmp::Ordering::Greater) }); }   // [O3, B row 1]\n        st.purge_log(&upto);\n", L_BROW),
        ("            self.update_purge_upto(purge_upto);\n", "            proof { crate::ports::openraft::shims::verus_glue::boundary_row(2, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.state.purge_upto, &Some(purge_upto)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)); }   // [O3, B row 2]\n            self.update_purge_upto(purge_upto);\n", L_BROW),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            log_id.is_some(),\n", "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(3, log_id is Some); }   // [O3, B row 3]\n        crate::ports::openraft::shims::verus_glue::debug_assert!(\n            log_id.is_some(),\n", L_BROW),
        ("    pub(crate) fn purge_log(&mut self) {\n", "    pub(crate) fn purge_log(&mut self)\n        ensures self.state.vote == old(self.state).vote, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, self.state.snapshot_meta == old(self.state).snapshot_meta, self.state.purge_upto == old(self.state).purge_upto, *self.config == *old(self.config),\n    {\n", L_SPEC),
        ("    pub(crate) fn schedule_policy_based_purge(&mut self) {\n", "    pub(crate) fn schedule_policy_based_purge(&mut self)\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, self.state.snapshot_meta == old(self.state).snapshot_meta, *self.config == *old(self.config), old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn update_purge_upto(&mut self, purge_upto: LogIdOf) {\n", "    pub(crate) fn update_purge_upto(&mut self, purge_upto: LogIdOf)\n        requires <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.state.purge_upto, &Some(purge_upto)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),   // [B row] the purge target never moves back (openraft's own check)\n        ensures self.state.vote == old(self.state).vote, self.state.log_ids == old(self.state).log_ids, self.state.membership_state == old(self.state).membership_state, self.state.io_state == old(self.state).io_state, self.state.snapshot_meta == old(self.state).snapshot_meta, self.state.purge_upto == Some(purge_upto), *self.config == *old(self.config), old(self.state).wf() ==> self.state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n", L_SPEC),
        ("    pub(crate) fn calc_purge_upto(&self) -> Option<LogIdOf> {\n", "    pub(crate) fn calc_purge_upto(&self) -> Option<LogIdOf>\n        ensures *self.state == *old(self.state), *self.config == *old(self.config),\n    {\n", L_SPEC),
    ],
    ("openraft", "raft/message/log_segment.rs"): [
        ("    pub fn new(prev_log_id: Option<LogIdOf>, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) -> Self {\n", "    pub fn new(prev_log_id: Option<LogIdOf>, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) -> (r: Self)\n        ensures r.prev_log_id == prev_log_id, r.entries == entries,\n    {\n", L_SPEC),
    ],
    ("openraft", "vote/raft_term/raft_term_impls.rs"): [
        ("    fn next(&self) -> Self {\n        crate::ports::openraft::shims::verus_glue::succ(*self)\n", "    fn next(&self) -> (r: Self)\n        ensures r == crate::ports::openraft::shims::verus_glue::succ_spec(*self),\n    {\n        crate::ports::openraft::shims::verus_glue::succ(*self)\n", L_SPEC),
    ],
    ("openraft", "engine/engine_config.rs"): [
        ("    pub(crate) fn resample_election_timeout(&mut self) {\n", "    pub(crate) fn resample_election_timeout(&mut self)\n        ensures self.id == old(self).id, self.timer_config.leader_lease == old(self).timer_config.leader_lease, self.quorum_loss_probe_interval == old(self).quorum_loss_probe_interval, self.max_in_snapshot_log_to_keep == old(self).max_in_snapshot_log_to_keep, self.purge_batch_size == old(self).purge_batch_size, self.allow_log_reversion == old(self).allow_log_reversion,\n    {\n", L_SPEC),
    ],
    ("openraft", "raft_state/io_state/io_id.rs"): [
        ("    pub(crate) fn new(vote: &VoteOf) -> Self {\n", "    pub(crate) fn new(vote: &VoteOf) -> (r: Self)\n        ensures r == IOId::of_vote_spec(*vote),\n    {\n", L_SPEC),
        ("    pub(crate) fn new_vote_io(vote: UncommittedVoteOf) -> Self {\n", "    pub(crate) fn new_vote_io(vote: UncommittedVoteOf) -> (r: Self)\n        ensures r == IOId::Vote(vote),\n    {\n", L_SPEC),
        ("    pub(crate) fn new_log_io(committed_vote: CommittedVoteOf, last_log_id: Option<LogIdOf>) -> Self {\n", "    pub(crate) fn new_log_io(committed_vote: CommittedVoteOf, last_log_id: Option<LogIdOf>) -> (r: Self)\n        ensures r == IOId::Log(LogIOId { committed_vote, log_id: last_log_id }),\n    {\n", L_SPEC),
        ("            Self::Vote(non_committed_vote) => non_committed_vote.clone().into_vote(),\n            Self::Log(log_io_id) => log_io_id.committed_vote.clone().into_vote(),\n",
         "            Self::Vote(non_committed_vote) => non_committed_vote.clone().into_internal_vote(),\n            Self::Log(log_io_id) => log_io_id.committed_vote.clone().into_internal_vote(),\n", L_T3),
        ("    pub(crate) fn to_app_vote(&self) -> VoteOf {\n", "    pub(crate) fn to_app_vote(&self) -> (r: VoteOf)\n        ensures r.leader_id == self.io_vote_parts().0, r.committed == self.io_vote_parts().1,\n    {\n", L_SPEC),
        ("#[derive(Debug, Clone)]\n#[derive(PartialEq, Eq)]\npub enum IOId\n", "#[derive(Debug, Clone, Copy)]\n#[derive(PartialEq, Eq)]\npub enum IOId\n", L_T16),
        ("    pub(crate) fn as_ref_vote(&self) -> RefVote<'_, <C as crate::ports::openraft::RaftTypeConfig>::LeaderId> {\n",
         "    pub(crate) fn as_ref_vote(&self) -> (r: RefVote<'_, <C as crate::ports::openraft::RaftTypeConfig>::LeaderId>)\n"
         "        ensures *r.leader_id == self.io_vote_parts().0, r.committed == self.io_vote_parts().1,\n    {\n", L_SPEC),
        ("    pub(crate) fn last_log_id(&self) -> Option<&LogIdOf> {\n",
         "    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)\n"
         "        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None },\n    {\n", L_SPEC),
    ],
}

# The order specifications, appended inside each file's `verus!` block (with the O2 stubs that stay).
# Generic parameters reach their specifications by UFCS (`<T as PartialOrdSpec>::…`: the extension trait is
# not in the files' scope).
PS = "vstd::std_specs::cmp::PartialOrdSpec"
OS = "vstd::std_specs::cmp::OrdSpec"
ORD = "core::cmp::Ordering"

REF_VOTE_SPEC = f"""
// [O3] The vote order (`RefVote::partial_cmp`): leader ids first; two incomparable leader ids are
// ordered by the committed flag (a committed vote above an uncommitted one); two committed or two
// uncommitted votes with incomparable leader ids are incomparable.
pub open spec fn ref_vote_cmp_spec<LID: RaftLeaderId>(a: LID, ac: bool, b: LID, bc: bool) -> Option<{ORD}> {{
    match <LID as {PS}>::partial_cmp_spec(&a, &b) {{
        Some({ORD}::Equal) => if ac == bc {{ Some({ORD}::Equal) }} else if ac {{ Some({ORD}::Greater) }} else {{ Some({ORD}::Less) }},
        None => match (ac, bc) {{
            (false, false) => None,
            (true, false) => Some({ORD}::Greater),
            (false, true) => Some({ORD}::Less),
            (true, true) => None,
        }},
        o => o,
    }}
}}

impl<'a, LID> vstd::std_specs::cmp::PartialOrdSpecImpl<RefVote<'a, LID>> for RefVote<'a, LID>
where LID: RaftLeaderId
{{
    open spec fn obeys_partial_cmp_spec() -> bool {{ <LID as {PS}>::obeys_partial_cmp_spec() }}
    open spec fn partial_cmp_spec(&self, other: &RefVote<'a, LID>) -> Option<{ORD}> {{
        ref_vote_cmp_spec(*self.leader_id, self.committed, *other.leader_id, other.committed)
    }}
}}
"""
VOTE_SPEC = f"""
// [O3] `Vote`'s order is the vote order (its `partial_cmp` goes through `RefVote`), verified.
impl<LID> vstd::std_specs::cmp::PartialOrdSpecImpl<Vote<LID>> for Vote<LID>
where LID: RaftLeaderId
{{
    open spec fn obeys_partial_cmp_spec() -> bool {{ <LID as {PS}>::obeys_partial_cmp_spec() }}
    open spec fn partial_cmp_spec(&self, other: &Vote<LID>) -> Option<{ORD}> {{
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(self.leader_id, self.committed, other.leader_id, other.committed)
    }}
}}
"""
def derived_pord(generics, where, ty, body, obeys):
    return f"""
// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
impl{generics} vstd::std_specs::cmp::PartialOrdSpecImpl<{ty}> for {ty}
{where}{{
    open spec fn obeys_partial_cmp_spec() -> bool {{ {obeys} }}
    open spec fn partial_cmp_spec(&self, other: &{ty}) -> Option<{ORD}> {{
        {body}
    }}
}}
"""
def derived_ord(generics, where, ty, body, obeys):
    return f"""
// [O3] The derived total order (std's `derive(Ord)`: lexicographic over the fields; trusted)
impl{generics} vstd::std_specs::cmp::OrdSpecImpl for {ty}
{where}{{
    open spec fn obeys_cmp_spec() -> bool {{ {obeys} }}
    open spec fn cmp_spec(&self, other: &{ty}) -> {ORD} {{
        {body}
    }}
}}
"""
W_LID = "where LID: RaftLeaderId\n"
W_TN = "where\n    Term: RaftTerm,\n    NID: NodeId,\n"
W_CLID = "where CLID: RaftCommittedLeaderId\n"
def pcmp(ty, a, b): return f"<{ty} as {PS}>::partial_cmp_spec({a}, {b})"
def cmp(ty, a, b): return f"<{ty} as {OS}>::cmp_spec({a}, {b})"
def obeys_p(*tys): return " && ".join(f"<{ty} as {PS}>::obeys_partial_cmp_spec()" for ty in tys)
def obeys_o(*tys): return " && ".join(f"<{ty} as {OS}>::obeys_cmp_spec()" for ty in tys)
def lex_p(t1, a1, b1, t2, a2, b2): return f"match {pcmp(t1, a1, b1)} {{ Some({ORD}::Equal) => {pcmp(t2, a2, b2)}, o => o }}"
def lex_o(t1, a1, b1, t2, a2, b2): return f"match {cmp(t1, a1, b1)} {{ {ORD}::Equal => {cmp(t2, a2, b2)}, o => o }}"

IO_ID_SPEC = f"""
// [O3] `IOId`'s order (hand-written `partial_cmp`): the vote order on the io's vote (a vote io is
// uncommitted, a log io committed), then the log position; verified.
impl IOId
{{
    pub open spec fn io_vote_parts(&self) -> (LeaderIdOf, bool) {{
        match self {{
            IOId::Vote(v) => (v.leader_id, false),
            IOId::Log(l) => (l.committed_vote.leader_id, true),
        }}
    }}

    pub open spec fn last_log_id_spec(&self) -> Option<LogIdOf> {{
        match self {{
            IOId::Vote(_) => None,
            IOId::Log(l) => l.log_id,
        }}
    }}

    /// [O3] `IOId::new(vote)` in specifications: a vote io for an uncommitted vote, a log io (no position) for a committed one
    pub open spec fn of_vote_spec(v: VoteOf) -> IOId {{
        if v.committed {{
            IOId::Log(LogIOId {{ committed_vote: crate::ports::openraft::vote::committed::CommittedVote {{ leader_id: v.leader_id }}, log_id: None }})
        }} else {{
            IOId::Vote(crate::ports::openraft::vote::non_committed::UncommittedVote {{ leader_id: v.leader_id }})
        }}
    }}
}}

impl vstd::std_specs::cmp::PartialOrdSpecImpl<IOId> for IOId
{{
    open spec fn obeys_partial_cmp_spec() -> bool {{ {obeys_p("LeaderIdOf")} }}
    open spec fn partial_cmp_spec(&self, other: &IOId) -> Option<{ORD}> {{
        let (a, ac) = self.io_vote_parts();
        let (b, bc) = other.io_vote_parts();
        match crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) {{
            Some({ORD}::Less) => Some({ORD}::Less),
            Some({ORD}::Greater) => Some({ORD}::Greater),
            Some({ORD}::Equal) => {pcmp("Option<LogIdOf>", "&self.last_log_id_spec()", "&other.last_log_id_spec()")},
            None => None,
        }}
    }}
}}
"""

def copy_clone(generics, where, ty):
    return f"""
// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl{generics} Clone for {ty}
{where}{{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {{
        *self
    }}
}}
"""
def clone_spec(generics, where, ty):
    return f"""
// [O3, T15] the derived `Clone` is the identity (every field's clone is, at this type configuration); trusted
pub assume_specification{generics}[ <{ty} as Clone>::clone ](a: &{ty}) -> (r: {ty})
    {where}    ensures r == *a;
"""
LOG_ID_LIST_SPEC = """
// [O3] the list's last id in specifications (`last()`), and its well-formedness: the key log ids are
// strictly ascending (by the log-id order) and above the purged id
impl<CLID> LogIdList<CLID>
where CLID: RaftCommittedLeaderId
{
    pub open spec fn last_spec(&self) -> Option<LogId<CLID>> {
        if self.key_log_ids.len() > 0 { Some(self.key_log_ids[self.key_log_ids.len() - 1]) } else { self.purged }
    }

    /// [O3] Well formed: the key log ids' indices strictly ascend and lie above the purged id's. (The
    /// leader-monotone half, needed for truncation, returns with O4's log view; S row 27.)
    #[verifier::opaque]
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int, j: int| #![trigger self.key_log_ids[i], self.key_log_ids[j]] 0 <= i < self.key_log_ids.len() - 1 && j == i + 1 ==> self.key_log_ids[i].index < self.key_log_ids[j].index
        &&& match self.purged {
            None => true,
            Some(p) => self.key_log_ids.len() > 0 ==> p.index < self.key_log_ids[0].index,
        }
    }
}
"""
RS_SPEC = """
// [O3] the state's rules in specifications: the commit rule (the precondition of `MembershipState::commit`),
// the accepted-IO rule, the append rule, and well-formedness (the log ids well formed, the accepted IO's
// vote at most the current vote, the log's last leader id at most the current vote's)
impl RaftState
{
    pub open spec fn accept_ok(&self, io: IOId) -> bool {
        crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, io)
    }

    pub open spec fn accept_vote_ok(&self, v: crate::ports::openraft::type_config::alias::CommittedVoteOf) -> bool {
        crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, IOId::Log(LogIOId { committed_vote: v, log_id: None }))
    }

    pub open spec fn append_ok(&self, first: LogIdOf) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&first, &l) == Some(core::cmp::Ordering::Greater) }
    }

    pub open spec fn log_below_vote(&self) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => <CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.data.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) }
    }

    #[verifier::opaque]
    pub open spec fn wf(&self) -> bool {
        &&& self.log_ids.wf()
        &&& crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, IOId::of_vote_spec(self.vote.data))
        &&& self.log_below_vote()
    }

    /// [O3] `is_leading`/`is_leader` in specifications (the node is in the effective membership or a committed voter, and holds the vote)
    pub open spec fn is_leading_spec(&self, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        (self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id)) && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.vote.data.leader_id) == id
    }

    pub open spec fn is_leader_spec(&self, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        self.is_leading_spec(id) && self.vote.data.committed
    }

    /// [K row] the log index does not saturate: two indices of room before `u64::MAX` (an appended batch is bounded separately)
    pub open spec fn has_room(&self) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => l.index as int + 2 <= u64::MAX as int }
    }

    pub open spec fn commit_ok(&self, committed: Option<LogIdOf>) -> bool {
        let effective = (*self.membership_state.effective).log_id;
        let current = (*self.membership_state.committed).log_id;
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&committed, &effective) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
            && <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&current, &effective) == Some(core::cmp::Ordering::Less)
            ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&committed), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&effective)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
    }
}
"""
ENGINE_SPEC = """
// [O3] The Engine's well-formedness: the state is well formed; a leader, when there is one, is well formed,
// its last log id is the log's, its vote is the state's (committed), and a committed id above its noop id
// is one of its own entries; a candidate (pre-candidate), when there is one, is well formed, its vote is
// uncommitted and the state's, and its last log id is the log's, whose last leader id it dominates.
impl Engine
{
    /// [O3] The leader's shape (the vote-independent part of `leader_wf`): well formed, its last id the log's last.
    pub(crate) open spec fn leader_shape(leader: Option<Box<Leader<LeaderQuorumSet>>>, state: RaftState) -> bool {
        match leader { None => true, Some(l) => (*l).wf() && (*l).last_log_id == state.log_ids.last_spec() }
    }

    #[verifier::opaque]
    pub(crate) open spec fn leader_wf(leader: Option<Box<Leader<LeaderQuorumSet>>>, state: RaftState) -> bool {
        match leader {
            None => true,
            Some(l) => {
                &&& (*l).wf()
                &&& (*l).transfer_to is None || true
                &&& (*l).last_log_id == state.log_ids.last_spec()
                &&& (*l).committed_vote.leader_id == state.vote.data.leader_id
                &&& state.vote.data.committed
            }
        }
    }

    /// [O3] Under the state's invariant, a leader whose last id is the log's last and whose vote is the state's
    /// committed vote may append: its next id continues the log and its vote is at least the accepted io's.
    pub proof fn lemma_leader_append_ok(leader: Leader<LeaderQuorumSet>, state: RaftState)
        requires state.wf(), state.has_room(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,
        ensures
            state.append_ok(crate::ports::openraft::log_id::LogId { leader_id: crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&leader.committed_vote.leader_id), index: <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) }),
            state.accept_vote_ok(leader.committed_vote),
    {
        reveal(RaftState::wf);
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        broadcast use vstd::laws_cmp::group_laws_cmp;
    }

    #[verifier::opaque]
    pub(crate) open spec fn pre_candidate_wf(c: Option<Candidate<LeaderQuorumSet>>) -> bool {
        match c { None => true, Some(c) => c.wf() }
    }

    #[verifier::opaque]
    pub(crate) open spec fn candidate_wf(c: Option<Candidate<LeaderQuorumSet>>, state: RaftState, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        match c {
            None => true,
            Some(c) => {
                &&& c.wf()
                &&& !c.vote.committed
                &&& c.vote == state.vote.data
                &&& c.last_log_id == state.log_ids.last_spec()
                &&& crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&c.vote.leader_id) == id
                &&& (state.membership_state.contains_spec(id) || (*state.membership_state.committed).membership.is_voter_spec(id))   // the campaigner is a member (openraft elects only a voter of the effective or committed membership)
                &&& match state.log_ids.last_spec() { None => true, Some(l) => crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&c.vote.leader_id), &l.leader_id)) }
            }
        }
    }

    #[verifier::opaque]
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.state.wf()
        &&& Self::leader_wf(self.leader, self.state)
        &&& Self::candidate_wf(self.candidate, self.state, self.config.id)
        &&& Self::pre_candidate_wf(self.pre_candidate)
    }

    /// [B rows] what an AppendEntries request's segment is assumed to satisfy against this state (S4 and the
    /// shape of the batch): the entries follow `prev` consecutively and ascend; an id below the local commit is
    /// at most the committed id; a conflicting prev lies above the purged prefix and the committed membership.
    pub(crate) open spec fn append_request_ok(state: RaftState, segment: LogSegment) -> bool {
        let committed = state.io_state.apply_progress.accepted;
        &&& forall|i: int, j: int| #![trigger segment.entries[i], segment.entries[j]] 0 < i < segment.entries.len() && j == i - 1 ==> (segment.entries[i]).log_id_spec().index == segment.entries[j].log_id_spec().index + 1
        &&& forall|i: int| 0 <= i < segment.entries.len() ==> (#[trigger] segment.entries[i]).log_id_spec().index < u64::MAX   // [K row] the log index does not saturate
        &&& segment.entries.len() > 0 ==> segment.entries[0].log_id_spec().index == <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&segment.prev_log_id)
        &&& forall|i: int, j: int| #![trigger segment.entries[i], segment.entries[j]] 0 < i < segment.entries.len() && j == i - 1 ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(segment.entries[i]).log_id_spec(), &segment.entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater)
        &&& forall|i: int| 0 <= i < segment.entries.len() && (#[trigger] segment.entries[i]).log_id_spec().index < <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&committed) ==> crate::ports::openraft::shims::verus_glue::is_le(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(segment.entries[i].log_id_spec()), &committed))
        &&& match segment.prev_log_id {
            None => true,
            Some(p) => (p.index < <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&committed) ==> crate::ports::openraft::shims::verus_glue::is_le(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(p), &committed)))
                && p.index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged)
                && p.index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id),
        }
    }

    /// [B rows] what a snapshot request is assumed to satisfy: its last id is not beyond the sender's vote and lies
    /// above the local commit's index when above the committed id; the apply and snapshot cursors do not go
    /// backwards; the same membership log id carries the same membership.
    pub(crate) open spec fn snapshot_request_ok(state: RaftState, vote: VoteOf, snapshot: SmSnapshotOf) -> bool {
        // [K row] an InstallSnapshot request carries the leader's committed vote, never this node's own (as AppendEntries)
        &&& vote.committed
        &&& match snapshot.meta.last_log_id { None => true, Some(s) =>
                crate::ports::openraft::shims::verus_glue::is_le(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s.leader_id, &crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id)))
                && (match state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s, &c) == Some(core::cmp::Ordering::Greater) ==> s.index > c.index })
                && crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(state.io_state.apply_progress.accepted, s)
                && crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(state.io_state.snapshot.accepted, s) }
        &&& snapshot.meta.last_membership.log_id == (*state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*state.membership_state.committed).membership
    }
}
"""
ORDER_SPECS = {
    ("openraft", "engine/log_id_list.rs"): LOG_ID_LIST_SPEC,
    ("openraft", "engine/engine_impl.rs"): ENGINE_SPEC,
    ("openraft", "raft_state/mod.rs"): RS_SPEC,
    ("openraft", "vote/ref_vote.rs"): REF_VOTE_SPEC + derived_peq("<'a, LID>", W_LID, "RefVote<'a, LID>", peq("LID", "self.leader_id", "other.leader_id") + " && " + peq("bool", "&self.committed", "&other.committed"), obeys_e("LID")),
    ("openraft", "engine/leader_log_ids.rs"): copy_clone("<CLID>", W_CLID, "LeaderLogIds<CLID>"),
    ("openraft", "vote/vote.rs"): VOTE_SPEC + copy_clone("<LID>", W_LID, "Vote<LID>") + derived_peq("<LID>", W_LID, "Vote<LID>", peq("LID", "&self.leader_id", "&other.leader_id") + " && " + peq("bool", "&self.committed", "&other.committed"), obeys_e("LID")),
    ("openraft", "vote/non_committed.rs"): derived_pord("<LID>", W_LID, "UncommittedVote<LID>", pcmp("LID", "&self.leader_id", "&other.leader_id"), obeys_p("LID")) + copy_clone("<LID>", W_LID, "UncommittedVote<LID>") + derived_peq("<LID>", W_LID, "UncommittedVote<LID>", peq("LID", "&self.leader_id", "&other.leader_id"), obeys_e("LID")),
    ("openraft", "vote/committed.rs"): derived_pord("<LID>", W_LID, "CommittedVote<LID>", pcmp("LID", "&self.leader_id", "&other.leader_id"), obeys_p("LID")) + copy_clone("<LID>", W_LID, "CommittedVote<LID>") + derived_peq("<LID>", W_LID, "CommittedVote<LID>", peq("LID", "&self.leader_id", "&other.leader_id"), obeys_e("LID")),
    ("openraft", "vote/leader_id/leader_id_adv.rs"):
        derived_pord("<Term, NID>", W_TN, "LeaderId<Term, NID>", lex_p("Term", "&self.term", "&other.term", "NID", "&self.node_id", "&other.node_id"), obeys_p("Term", "NID"))
        + derived_ord("<Term, NID>", W_TN, "LeaderId<Term, NID>", lex_o("Term", "&self.term", "&other.term", "NID", "&self.node_id", "&other.node_id"), obeys_o("Term", "NID"))
        + copy_clone("<Term, NID>", W_TN, "LeaderId<Term, NID>")
        + derived_peq("<Term, NID>", W_TN, "LeaderId<Term, NID>", peq("Term", "&self.term", "&other.term") + " && " + peq("NID", "&self.node_id", "&other.node_id"), obeys_e("Term", "NID")),
    ("openraft", "log_id/mod.rs"):
        """
// [O3] a log id's value, for any form of a log id (owned, borrowed, reference form)
pub open spec fn log_id_of<LID: RaftLogId>(x: LID) -> LogId<LID::CommittedLeaderId> {
    LogId { leader_id: x.leader_id_spec(), index: x.index_spec() }
}
"""
        + derived_pord("<CLID>", W_CLID, "LogId<CLID>", lex_p("CLID", "&self.leader_id", "&other.leader_id", "u64", "&self.index", "&other.index"), obeys_p("CLID"))
        + derived_ord("<CLID>", W_CLID, "LogId<CLID>", lex_o("CLID", "&self.leader_id", "&other.leader_id", "u64", "&self.index", "&other.index"), obeys_o("CLID"))
        + copy_clone("<CLID>", W_CLID, "LogId<CLID>")
        + derived_peq("<CLID>", W_CLID, "LogId<CLID>", peq("CLID", "&self.leader_id", "&other.leader_id") + " && " + peq("u64", "&self.index", "&other.index"), obeys_e("CLID")),
    ("openraft", "log_id/ref_log_id.rs"):
        derived_pord("<'k, CLID>", W_CLID, "RefLogId<'k, CLID>", lex_p("CLID", "self.leader_id", "other.leader_id", "u64", "&self.index", "&other.index"), obeys_p("CLID"))
        + derived_ord("<'k, CLID>", W_CLID, "RefLogId<'k, CLID>", lex_o("CLID", "self.leader_id", "other.leader_id", "u64", "&self.index", "&other.index"), obeys_o("CLID"))
        + copy_clone("<'k, CLID>", W_CLID, "RefLogId<'k, CLID>")
        + derived_peq("<'k, CLID>", W_CLID, "RefLogId<'k, CLID>", peq("CLID", "self.leader_id", "other.leader_id") + " && " + peq("u64", "&self.index", "&other.index"), obeys_e("CLID")),
    ("openraft", "raft_state/io_state/log_io_id.rs"):
        derived_pord("", "", "LogIOId", lex_p("CommittedVoteOf", "&self.committed_vote", "&other.committed_vote", "Option<LogIdOf>", "&self.log_id", "&other.log_id"), obeys_p("CommittedVoteOf", "LogIdOf")),
    ("openraft", "membership/membership.rs"): """
// [O3, T16] `Membership`'s `Clone` written out, with what the proofs use of it: the configuration count
// (the sets' clones have no specification)
impl<NID, N> Clone for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn clone(&self) -> (r: Self)
        ensures r.configs.len() == self.configs.len(),
    {
        Membership { configs: self.configs.clone(), nodes: self.nodes.clone() }
    }
}

// [O3] voter membership in specifications (a node is a voter when some configuration contains it)
impl<NID, N> Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    pub open spec fn is_voter_spec(&self, id: NID) -> bool {
        exists|i: int| 0 <= i < self.configs.len() && #[trigger] self.configs[i]@.contains(id)
    }
}
""",
    ("openraft", "raft_state/io_state/io_id.rs"): IO_ID_SPEC,
}
