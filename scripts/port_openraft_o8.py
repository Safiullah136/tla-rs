# [O8-3] Membership changes (docs/ghost-log/openraft/coupling.md §2.13): the specifications of the functions that
# install a membership, the payload's membership in specifications, and the membership frame's exceptions. Pure
# additions (requires/ensures, spec fns, loop invariants, proof blocks), checked by the diff-2 lint. Applied after the
# O4 table and the ghost frames, so the anchors are the final text. Exact-text entries (old, new, label[, count]).
L_SPEC = "O8 contract (membership: requires/ensures, spec fns, loop invariants: a pure addition)"
CP = "crate::ports::openraft::coupling::"
MS = "crate::ports::openraft::coupling::member::"
CMP_GT = "== Some(core::cmp::Ordering::Greater)"

O8 = {
    ("openraft", "engine/engine_impl.rs"): [
        ("            self.state.io_state.cluster_committed.value is None,   // [O4-4 (d), K2] nor a cluster commit\n",
         "            self.state.io_state.cluster_committed.value is None,   // [O4-4 (d), K2] nor a cluster commit\n"
         "            " + MS + "mem_wf(self.state.universe(), membership) && " + MS + "mem_view(self.state.universe(), membership) == (self.state.gc().init_config, Set::<int>::empty()),   // [O8-3, K2] the initial membership is the initial configuration\n", L_SPEC),
        ("            assert(es.len() == 1 && es[0] == entry);\n",
         "            assert(es.len() == 1 && es[0] == entry);\n"
         "            assert(" + MS + "back_mems(es, 1) =~= Seq::<int>::empty());   // [O8-3] the initialization entry is the effective membership\n"
         "            assert(" + MS + "back_mems(es, 0) =~= seq![0int]);\n"
         "            " + MS + "lemma_mem_same(self.state.universe(), " + MS + "eff_mem(self.state), " + MS + "entry_mem(es[0]));\n", L_SPEC),
    ],
    ("openraft", "raft_state/mod.rs"): [
        ("            r.clock_progress.quorum_set == r.progress.quorum_set,   // [O4-7] the read clock counts the same voters\n",
         "            r.clock_progress.quorum_set == r.progress.quorum_set,   // [O4-7] the read clock counts the same voters\n            " + MS + "mem_same(*r.progress.quorum_set, " + MS + "eff_mem(*self)),   // [O8-3c] the leader counts the effective membership\n", L_SPEC),
    ],
    ("openraft", "raft_state/membership_state/mod.rs"): [
        ("                ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(committed_log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n    {\n",
         "                ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(committed_log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n        ensures self.effective == old(self).effective, self.committed == old(self).committed || self.committed == old(self).effective,   // [O8-3] the effective membership stays\n"
         "            // [S9 §4f] the committed membership becomes the effective one only when the committed id reaches it, by index (the B row above)\n"
         "            self.committed != old(self).committed ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(committed_log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*old(self).effective).log_id)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n    {\n", L_SPEC),
        ("            (*membership_snapshot).log_id == (*self.committed).log_id ==> (*membership_snapshot).membership == (*self.committed).membership,\n    {\n",
         "            (*membership_snapshot).log_id == (*self.committed).log_id ==> (*membership_snapshot).membership == (*self.committed).membership,\n"
         "        ensures   // [O8-3] a purged effective membership is replaced by the snapshot's; else each is kept or becomes the snapshot's\n"
         "            ((*old(self).effective).log_id is None || (*old(self).effective).log_id.unwrap().index <= snapshot_last_log_index) ==> self.committed == membership_snapshot && self.effective == membership_snapshot,\n"
         "            (self.effective == old(self).effective || self.effective == membership_snapshot) && (self.committed == old(self).committed || self.committed == membership_snapshot),\n"
         "            (*self.effective).log_id is None ==> self.committed == self.effective,\n"
         "            // [O8-3d] an effective entry beyond the snapshot is kept unless the snapshot's membership is at or above it; the committed one is replaced only by a greater log id\n"
         "            ((*old(self).effective).log_id matches Some(l) && l.index > snapshot_last_log_index && !((*membership_snapshot).log_id matches Some(x) && x.index >= l.index)) ==> self.effective == old(self).effective,\n"
         "            !((*old(self).effective).log_id is None || (*old(self).effective).log_id.unwrap().index <= snapshot_last_log_index) ==> (self.committed == old(self).committed || <Option<LogId<CLID>> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(*membership_snapshot).log_id, &(*old(self).committed).log_id) == Some(core::cmp::Ordering::Greater)),\n"
         "    {\n", L_SPEC),
        ("            <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*m).log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) == Some(core::cmp::Ordering::Greater),\n    {\n",
         "            <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*m).log_id), &<Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*self.effective).log_id)) == Some(core::cmp::Ordering::Greater),\n        ensures self.committed == old(self).effective, self.effective == m,   // [O8-3] the new entry is effective, the previous one committed\n    {\n", L_SPEC),
        ("            since >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.committed).log_id),\n    {\n",
         "            since >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*self.committed).log_id),\n"
         "        ensures   // [O8-3] a cut at or below the effective entry reverts it to the committed one\n"
         "            self.committed == old(self).committed,\n"
         "            ((*old(self).effective).log_id matches Some(l) && since <= l.index) ==> self.effective == old(self).committed,\n"
         "            !((*old(self).effective).log_id matches Some(l) && since <= l.index) ==> self.effective == old(self).effective,\n"
         "    {\n", L_SPEC),
    ],
    ("openraft", "membership/membership.rs"): [
        ("    fn clone(&self) -> (r: Self)\n        ensures r.configs.len() == self.configs.len(),\n    {\n",
         "    fn clone(&self) -> (r: Self)\n        ensures r.configs.len() == self.configs.len(),\n            forall|i: int| 0 <= i < r.configs.len() ==> (#[trigger] r.configs[i])@ == self.configs[i]@, r.nodes@ == self.nodes@,   // [O8-3] the configurations and the nodes are cloned\n    {\n", L_SPEC),
    ],
    ("openraft", "membership/stored_membership.rs"): [
        ("#[derive(Clone, Debug)]\n#[derive(PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct StoredMembership<CLID, NID, N>\n",
         "#[derive(Debug)]   // [O8-3, T16] the derived Clone written out below, with its specification\n#[derive(PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub struct StoredMembership<CLID, NID, N>\n", "O8 T16 (a derived Clone written out, with its specification)"),
        ("impl<CLID, NID, N> Default for StoredMembership<CLID, NID, N>\n",
         "impl<CLID, NID, N> Clone for StoredMembership<CLID, NID, N>   // [O8-3, T16]\n"
         "where   // [O8-3, T16]\n"
         "    CLID: RaftCommittedLeaderId,   // [O8-3, T16]\n"
         "    NID: NodeId,   // [O8-3, T16]\n"
         "    N: Node,   // [O8-3, T16]\n"
         "{   // [O8-3, T16]\n"
         "    fn clone(&self) -> (r: Self)   // [O8-3, T16]\n"
         "        ensures r.log_id == self.log_id, crate::ports::openraft::coupling::member::mem_same(r.membership, self.membership),\n"
         "    {   // [O8-3, T16]\n"
         "        Self { log_id: self.log_id, membership: self.membership.clone() }   // [O8-3, T16] a field-wise clone (the log id is Copy)\n"
         "    }   // [O8-3, T16]\n"
         "}   // [O8-3, T16]\n\n"
         "impl<CLID, NID, N> Default for StoredMembership<CLID, NID, N>\n", "O8 T16 (a derived Clone written out, with its specification)"),
        ("    pub fn new(log_id: Option<LogId<CLID>>, membership: Membership<NID, N>) -> Self {\n",
         "    pub fn new(log_id: Option<LogId<CLID>>, membership: Membership<NID, N>) -> (r: Self)\n        ensures r.log_id == log_id, r.membership == membership,   // [O8-3]\n    {\n", L_SPEC),
    ],
    ("openraft", "entry/raft_payload.rs"): [
        ("    fn with_membership(self, membership: Membership<Self::NodeId, Self::Node>) -> Self;\n",
         "    fn with_membership(self, membership: Membership<Self::NodeId, Self::Node>) -> (r: Self)\n        ensures r.has_membership_spec(), r.membership_spec() == membership;   // [O8-3]\n", L_SPEC),
        ("    fn membership(membership: Membership<Self::NodeId, Self::Node>) -> Self {\n",
         "    fn membership(membership: Membership<Self::NodeId, Self::Node>) -> (r: Self)\n        ensures r.has_membership_spec(), r.membership_spec() == membership,   // [O8-3]\n    {\n", L_SPEC),
        ("    fn get_membership(&self) -> Option<Membership<Self::NodeId, Self::Node>>;\n",
         "    /// [O8-3] The payload carries a membership, and which, in specifications.\n    spec fn has_membership_spec(&self) -> bool;\n\n    spec fn membership_spec(&self) -> Membership<Self::NodeId, Self::Node>;\n\n    fn get_membership(&self) -> (r: Option<Membership<Self::NodeId, Self::Node>>)\n        ensures r is Some == self.has_membership_spec(), r matches Some(m) ==> " + MS + "mem_same(m, self.membership_spec());\n", L_SPEC),
    ],
    ("openraft", "entry/payload.rs"): [
        ("    fn with_membership(self, membership: Membership<NID, N>) -> Self {\n",
         "    fn with_membership(self, membership: Membership<NID, N>) -> (r: Self)\n        ensures r.has_membership_spec(), r.membership_spec() == membership,   // [O8-3] the impl repeats the trait's ensures\n    {\n", L_SPEC),
        ("    fn get_membership(&self) -> (r: Option<Membership<NID, N>>)\n",
         "    open spec fn has_membership_spec(&self) -> bool { self is Membership }   // [O8-3]\n\n    open spec fn membership_spec(&self) -> Membership<NID, N> { self->Membership_0 }\n\n    fn get_membership(&self) -> (r: Option<Membership<NID, N>>)\n", L_SPEC),
    ],
    ("openraft", "entry/raft_entry.rs"): [
        ("        ensures <Self as RaftEntry>::log_id_spec(&r) == log_id;\n",
         "        ensures <Self as RaftEntry>::log_id_spec(&r) == log_id,\n            r.has_membership_spec() == payload.has_membership_spec(), r.membership_spec() == payload.membership_spec();   // [O8-3]\n", L_SPEC),
        ("    fn get_membership(\n        &self,\n    ) -> Option<Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>>;\n",
         "    /// [O8-3] The entry carries a membership, and which, in specifications.\n    spec fn has_membership_spec(&self) -> bool;\n\n    spec fn membership_spec(&self) -> Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>;\n\n    fn get_membership(\n        &self,\n    ) -> (r: Option<Membership<<Self::Payload as RaftPayload>::NodeId, <Self::Payload as RaftPayload>::Node>>)\n        ensures r is Some == self.has_membership_spec(), r matches Some(m) ==> " + MS + "mem_same(m, self.membership_spec());\n", L_SPEC),
    ],
    ("openraft", "entry/entry.rs"): [
        ("    fn new(log_id: LogId<CLID>, payload: P) -> (r: Self)\n        ensures r.log_id_spec() == log_id,\n",
         "    fn new(log_id: LogId<CLID>, payload: P) -> (r: Self)\n        ensures r.log_id_spec() == log_id,\n            r.has_membership_spec() == payload.has_membership_spec(), r.membership_spec() == payload.membership_spec(),   // [O8-3]\n", L_SPEC),
        ("    fn get_membership(&self) -> Option<Membership<P::NodeId, P::Node>> {\n",
         "    open spec fn has_membership_spec(&self) -> bool { self.payload.has_membership_spec() }   // [O8-3]\n\n    open spec fn membership_spec(&self) -> Membership<P::NodeId, P::Node> { self.payload.membership_spec() }\n\n    fn get_membership(&self) -> Option<Membership<P::NodeId, P::Node>> {\n", L_SPEC),
    ],
    ("openraft", "engine/handler/following_handler/mod.rs"): [
        # last_two_memberships: the last two membership entries, in order
        ("    fn last_two_memberships(entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) -> Vec<StoredMembershipOf> {\n",
         "    fn last_two_memberships(entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) -> (r: Vec<StoredMembershipOf>)\n"
         "        ensures   // [O8-3] the last two membership entries, in order\n"
         "            r.len() == " + MS + "back_mems(entries@, 0).len(),\n"
         "            forall|k: int| 0 <= k < r.len() ==> " + MS + "stored_at(#[trigger] r@[k], entries@, " + MS + "back_mems(entries@, 0)[k]),\n"
         "            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> r.len() == 0,\n"
         "    {\n", L_SPEC),
        ("            invariant i <= entries.len(),\n            decreases i,\n",
         "            invariant i <= entries.len(),\n"
         "                memberships.len() < 2,   // [O8-3]\n"
         "                memberships.len() == " + MS + "back_mems(entries@, i as int).len(),\n"
         "                forall|k: int| 0 <= k < memberships.len() ==> " + MS + "stored_at(#[trigger] memberships@[k], entries@, " + MS + "back_mems(entries@, i as int)[k]),\n"
         "            decreases i,\n", L_SPEC),
        ("                if memberships.len() == 2 {\n                    break;\n",
         "                if memberships.len() == 2 {\n"
         "                    proof {   // [O8-3] two found: the earlier entries add none\n"
         "                        " + MS + "lemma_back_mems_full(entries@, 0, i as int);\n"
         "                        assert(memberships.len() == " + MS + "back_mems(entries@, 0).len());\n"
         "                        assert(forall|k: int| 0 <= k < memberships.len() ==> " + MS + "stored_at(#[trigger] memberships@[k], entries@, " + MS + "back_mems(entries@, 0)[k]));\n"
         "                    }\n"
         "                    break;\n", L_SPEC),
        ("        }\n\n        memberships\n    }\n",
         "        }\n        proof { " + MS + "lemma_back_mems_facts(entries@, 0); }   // [O8-3]\n\n        memberships\n    }\n", L_SPEC),
        # append_membership, do_append_entries: no membership entry, no change
        ("        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n            state.log_ids == old(state).log_ids,   // [O4-4]\n",
         "        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n            state.log_ids == old(state).log_ids,   // [O4-4]\n            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]\n", L_SPEC),
        ("            state.log_ids.purged == old(state).log_ids.purged, state.log_ids.wf(),   // [O4-4]\n",
         "            state.log_ids.purged == old(state).log_ids.purged, state.log_ids.wf(),   // [O4-4]\n            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]\n"
         "            ({   // [O8-3] the last two membership entries become the committed and the effective one\n"
         "                let p = " + MS + "back_mems(entries@, 0);\n"
         "                &&& p.len() == 0 ==> state.membership_state == old(state).membership_state\n"
         "                &&& p.len() == 1 ==> state.membership_state.committed == old(state).membership_state.effective && " + MS + "stored_at(*state.membership_state.effective, entries@, p[0])\n"
         "                &&& p.len() == 2 ==> " + MS + "stored_at(*state.membership_state.committed, entries@, p[0]) && " + MS + "stored_at(*state.membership_state.effective, entries@, p[1])\n"
         "            }),\n", L_SPEC),
        # truncate_logs, ensure_log_consecutive: a revert at most
        ("        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.io_state == old(state).io_state, *config == *old(config), state.wf(),\n",
         "        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.io_state == old(state).io_state, *config == *old(config), state.wf(),\n"
         "            " + MS + "mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]\n"
         "            old(state).log_ids.last_index_view() < u64::MAX ==> state.membership_state == (if old(state).log_ids.at_view(since as int) is Some { " + MS + "mem_cut(old(state).membership_state, since as int) } else { old(state).membership_state }),   // [O8-3d] a cut at `since` reverts a cut-away effective entry\n", L_SPEC),
        ("r is Ok ==> (*state == *old(state) && *config == *old(config)),",
         "r is Ok ==> (*state == *old(state) && *config == *old(config)), " + MS + "mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]\n           ", L_SPEC),
        # append_membership: the last two become the committed and the effective membership
        ("            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let memberships = Self::last_two_memberships(entries);\n",
         "            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]\n"
         "            ({   // [O8-3] the last two membership entries become the committed and the effective one\n"
         "                let p = " + MS + "back_mems(entries@, 0);\n"
         "                &&& p.len() == 0 ==> state.membership_state == old(state).membership_state\n"
         "                &&& p.len() == 1 ==> state.membership_state.committed == old(state).membership_state.effective && " + MS + "stored_at(*state.membership_state.effective, entries@, p[0])\n"
         "                &&& p.len() == 2 ==> " + MS + "stored_at(*state.membership_state.committed, entries@, p[0]) && " + MS + "stored_at(*state.membership_state.effective, entries@, p[1])\n"
         "            }),\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let memberships = Self::last_two_memberships(entries);\n"
         "        let ghost ms0 = state.membership_state;   // [O8-3]\n        let ghost mseq = memberships@;\n        proof { " + MS + "lemma_back_mems_facts(entries@, 0); }\n", L_SPEC),
        ("        for m in memberships.into_iter() {\n            crate::ports::openraft::shims::tracing::debug!(\"apply membership config from leader: {}\", m);\n",
         "        for m in it: memberships.into_iter()\n"
         "            invariant   // [O8-3] the memberships applied so far\n"
         "                mseq.len() <= 2,\n"
         "                it.history@.len() <= mseq.len(),\n"
         "                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == mseq[k],\n"
         "                it.history@.len() == 0 ==> state.membership_state == ms0,\n"
         "                it.history@.len() == 1 ==> state.membership_state.committed == ms0.effective && *state.membership_state.effective == mseq[0],\n"
         "                it.history@.len() == 2 ==> *state.membership_state.committed == mseq[0] && *state.membership_state.effective == mseq[1],\n"
         "        {\n            crate::ports::openraft::shims::tracing::debug!(\"apply membership config from leader: {}\", m);\n", L_SPEC),
        # snapshot install: a revert at most, then the snapshot's membership
        ("*config == *old(config),   // [O4-5] the membership and the server state only\n",
         "*config == *old(config),   // [O4-5] the membership and the server state only\n            " + MS + "mem_snap(old(state).membership_state, state.membership_state, membership, snapshot_last_log_index as int),   // [O8-3d]\n", L_SPEC),
        ("            r is None ==> *state == *old(state),   // [O4-5] declined\n",
         "            r is None ==> *state == *old(state),   // [O4-5] declined\n            (r is Some && old(state).reader_ok()) ==> " + MS + "snap_mem_rel(*old(state), state.membership_state, snapshot.meta.last_membership, snapshot.meta.last_log_id.unwrap()),   // [O8-3d] a conflict's cut above the commit, then the snapshot's membership\n", L_SPEC),
        ("                        && (old(state).log_ids.at_view(p.index as int) is None ==> state.log_ids == old(state).log_ids))\n                },\n                None => false,\n",
         "                        && (old(state).log_ids.at_view(p.index as int) is None ==> state.log_ids == old(state).log_ids))\n"
         "                    &&& old(state).log_ids.last_index_view() < u64::MAX ==> state.membership_state == (if old(state).log_ids.at_view(p.index as int) is Some { " + MS + "mem_cut(old(state).membership_state, p.index as int) } else { old(state).membership_state })   // [O8-3d]\n"
         "                },\n                None => false,\n", L_SPEC),
        # append_entries (follower): a revert at most when no entry carries a membership
        ("        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state.log_progress.accepted is Some,\n",
         "        ensures state.gs == old(state).gs, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state.log_progress.accepted is Some,\n            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> " + MS + "mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]\n"
         "            (old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX) ==> ({   // [O8-3d] the cut at the first conflict, then the batch's last two membership entries\n"
         "                let fc = crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0);\n"
         "                &&& fc == entries.len() ==> state.membership_state == old(state).membership_state\n"
         "                &&& fc < entries.len() ==> " + MS + "mem_appended(" + MS + "mem_cut_if(old(state).membership_state, entries@[fc].log_id.index as int, old(state).log_ids.at_view(entries@[fc].log_id.index as int) is Some), state.membership_state, entries@.subrange(fc, entries.len() as int))\n"
         "                // B row 25: a conflicting entry lies above the committed membership\n"
         "                &&& fc < entries.len() ==> entries@[fc].log_id.index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*old(state).membership_state.committed).log_id)\n"
         "            }),\n", L_SPEC),
    ],
}


def apply(out, key, counts):
    if key not in O8:
        return out
    text = "\n".join(out)
    for entry in O8[key]:
        a, b, label = entry[:3]
        want = entry[3] if len(entry) > 3 else 1
        n = text.count(a)
        if n != want:
            first = a.split("\n")[0].strip()
            k = text.find(first)
            ctx = text[max(0, k - 300):k + 600] if k >= 0 else "(first line not found)"
            raise AssertionError(f"{key}: expected {want} match(es), found {n}:\n{a}\n--- context ---\n{ctx}")
        text = text.replace(a, b)
        counts[label] = counts.get(label, 0) + n
    return text.split("\n")
