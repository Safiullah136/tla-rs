# [O2, T3] Per-site rewrites of the iterator chains, closures and generic iterator arguments Verus
# does not take, applied by scripts/port_seed_openraft.py after its own O2 table (exact text of the
# transformed file -> replacement, ledger label, expected count). Each rewrite keeps the original's
# statement order and effect; the ledger of docs/ghost-log/openraft/port-audit.md records them.

G = "crate::ports::openraft::shims::verus_glue::"
LOOP = "T3 (iterator chain: explicit loop)"
ARG = "T4 (generic iterator argument: concrete collection)"
RET = "T4 (impl-Trait return: concrete collection)"
API = "T4 (quorum-set `ids`: a set, not an iterator)"

T3_EXTRA = {
    ("openraft", "utime.rs"): [
        ('            Some(utime) => now > utime + self.lease + timeout,\n',
         '            Some(utime) => now > crate::ports::openraft::shims::verus_glue::instant_add(crate::ports::openraft::shims::verus_glue::instant_add(utime, self.lease), timeout),\n',
         'T11 (host operation through a glue function)'),
    ],
    ("openraft", "engine/pending_responds.rs"): [
        ('    fn next(&mut self) -> Option<Self::Item> {\n',
         '    #[verifier::exec_allows_no_decreases_clause]\n    fn next(&mut self) -> Option<Self::Item> {\n',
         'termination not proved: exec_allows_no_decreases_clause (ledger)'),
    ],
    ("openraft", "engine/handler/leader_handler/mod.rs"): [
        ('        let elapsed = age - leader_lease;\n        let slot = elapsed.as_nanos() / period.as_nanos();\n',
         '        let elapsed = crate::ports::openraft::shims::verus_glue::duration_sub(age, leader_lease);\n        let slot = crate::ports::openraft::shims::verus_glue::nanos_div(elapsed, period);\n',
         'T11 (host operation through a glue function)'),
        ("""    pub(crate) fn leader_append_entries<I>(&mut self, payloads: I) -> Option<LeaderLogIds<CommittedLeaderIdOf>>
    where I: IntoIterator<Item = PayloadOf> + AsRef<[PayloadOf]> {
        let log_ids = self.leader.assign_log_ids(payloads.as_ref().len())?;

        self.state.extend_log_ids_from_same_leader(log_ids.clone());

        let mut membership_entry = None;
        let entries: BatchOf<_> = payloads
            .into_iter()
            .zip(log_ids.clone())
            .map(|(payload, log_id)| {
                crate::ports::openraft::shims::tracing::debug!("assign log id: {}", log_id);
                let entry = <C as crate::ports::openraft::RaftTypeConfig>::Entry::new(log_id, payload);
                if let Some(m) = entry.get_membership() {
                    crate::ports::openraft::shims::verus_glue::debug_assert!(
                        membership_entry.is_none(),
                        "only one membership entry is allowed in a batch"
                    );
                    membership_entry = Some((entry.log_id(), m));
                }
                entry
            })
            .collect();
""", """    pub(crate) fn leader_append_entries(&mut self, payloads: Vec<PayloadOf>) -> Option<LeaderLogIds<CommittedLeaderIdOf>> {
        let log_ids = self.leader.assign_log_ids(payloads.len())?;

        self.state.extend_log_ids_from_same_leader(log_ids.clone());

        let mut membership_entry = None;
        let mut entries: BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry> = Vec::new();
        let mut log_id_it = log_ids.clone().into_iter();
        for payload in payloads.into_iter() {
            let log_id = match log_id_it.next() {
                Some(log_id) => log_id,
                None => break,
            };
            crate::ports::openraft::shims::tracing::debug!("assign log id: {}", log_id);
            let entry = <C as crate::ports::openraft::RaftTypeConfig>::Entry::new(log_id, payload);
            if let Some(m) = entry.get_membership() {
                crate::ports::openraft::shims::verus_glue::debug_assert!(
                    membership_entry.is_none(),
                    "only one membership entry is allowed in a batch"
                );
                membership_entry = Some((entry.log_id(), m));
            }
            entries.push(entry);
        }
""", LOOP)],
    ("openraft", "engine/engine_impl.rs"): [
        # `Option::as_deref` through `Box`: an explicit match (the `Deref` projection has no Verus form)
        ("        self.leader.as_deref()\n    }", "        match &self.leader {\n            Some(leader) => Some(&**leader),\n            None => None,\n        }\n    }",
         "T3 (Option combinator with a closure: match)"),
        ("        self.leader.as_deref_mut()\n    }", "        match &mut self.leader {\n            Some(leader) => Some(&mut **leader),\n            None => None,\n        }\n    }",
         "T3 (Option combinator with a closure: match)"),
        ("        if let Some(leader) = self.leader.as_deref() {\n", "        if let Some(leader) = self.leader_ref() {\n",
         "T3 (Option combinator with a closure: match)", 2),
        ("leader_append_entries([<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);",
         "leader_append_entries(vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);", ARG)],
    ("openraft", "engine/handler/vote_handler/mod.rs"): [
        ('    ) -> Option<OneshotSenderOf<T>>\n    where\n        T: Debug + Eq + OptionalSend,\n', '    ) -> (r: Option<OneshotSenderOf<T>>)   // [O3] the result named for the contract\n    where\n        T: Debug + Eq + OptionalSend,\n', 'O3 contract (spec fn / requires / ensures: a pure addition)'),
        ('        F: Fn(&RaftState, RejectVote) -> T,\n    {\n',
         '        F: Fn(&RaftState, RejectVote) -> T,\n        requires forall|s: &RaftState, e: RejectVote| f.requires((s, e)), self.state.wf(), self.state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*self.leader, *self.state),   // [O3 contract]\n        ensures *self.config == *old(self.config), r is Some ==> (self.state.vote.data == *vote && self.state.wf()), (r is Some && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id) ==> ((*self.leader) is None && self.state.log_ids == old(self.state).log_ids && self.state.membership_state == old(self.state).membership_state && self.state.io_state.apply_progress == old(self.state).io_state.apply_progress && self.state.io_state.snapshot == old(self.state).io_state.snapshot),   // [O3 contract]\n    {\n',
         'closure parameter contract: `requires f.requires(..)` (raft-rs A2 rule)'),
        ("leader_append_entries([<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);",
         "leader_append_entries(vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);", ARG)],
    ("openraft", "engine/log_id_list.rs"): [
        ("""    pub fn new(purged: Option<LogId<CLID>>, key_log_ids: impl IntoIterator<Item = LogId<CLID>>) -> Self {
        Self {
            purged,
            key_log_ids: key_log_ids.into_iter().collect(),
        }
    }
""", """    pub fn new(purged: Option<LogId<CLID>>, key_log_ids: Vec<LogId<CLID>>) -> Self {
        Self {
            purged,
            key_log_ids,
        }
    }
""", ARG),
        ("""    pub(crate) fn extend_from_same_leader<LID, I>(&mut self, new_ids: I)
    where
        LID: RaftLogId<CommittedLeaderId = CLID>,
        I: IntoIterator<Item = LID>,
        <I as IntoIterator>::IntoIter: DoubleEndedIterator,
    {
        let mut it = new_ids.into_iter();
        if let Some(first) = it.next() {
            self.append(first.to_log_id());

            if let Some(last) = it.next_back() {
                crate::ports::openraft::shims::verus_glue::debug_assert_eq!(last.committed_leader_id(), first.committed_leader_id());

                if last != first {
                    self.append(last.to_log_id());
                }
            }
        }
    }
""", """    pub(crate) fn extend_from_same_leader(&mut self, new_ids: LeaderLogIds<CLID>) {
        // [O2, T4] the ids of one leader are a range `[first, last]`: its first and last elements
        // (the original walked them as a double-ended iterator; empty when `first > last`)
        let first = new_ids.first_log_id();
        let last = new_ids.last_log_id();
        if first.index() <= last.index() {
            self.append(first.clone());

            if last != first {
                self.append(last);
            }
        }
    }
""", ARG),
        ("""    pub(crate) fn extend<LID, I>(&mut self, new_ids: I)
    where
        LID: RaftLogId<CommittedLeaderId = CLID>,
        I: IntoIterator<Item = LID>,
    {
""", """    pub(crate) fn extend<LID>(&mut self, new_ids: Vec<LID>)
    where LID: RaftLogId<CommittedLeaderId = CLID>
    {
""", ARG),
        ("        let res = self.key_log_ids.binary_search_by(|log_id| log_id.index().cmp(&at));\n",
         "        let res = " + G + "binary_search_by_index(&self.key_log_ids, at);\n",
         "T11 (host operation through a glue function)"),
        ("        let res = self.key_log_ids.binary_search_by(|log_id| log_id.index().cmp(&upto_index));\n",
         "        let res = " + G + "binary_search_by_index(&self.key_log_ids, upto_index);\n",
         "T11 (host operation through a glue function)"),
        ("        let res = self.key_log_ids.binary_search_by(|log_id| log_id.index().cmp(&index));\n",
         "        let res = " + G + "binary_search_by_index(&self.key_log_ids, index);\n",
         "T11 (host operation through a glue function)")],
    ("openraft", "raft_state/mod.rs"): [
        ("use crate::ports::openraft::progress::inflight_id::InflightId;\n",
         "use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;\nuse crate::ports::openraft::progress::inflight_id::InflightId;\n", ARG),
        ("""    pub(crate) fn extend_log_ids_from_same_leader<LID, I>(&mut self, new_log_ids: I)
    where
        LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>,
        I: IntoIterator<Item = LID>,
        <I as IntoIterator>::IntoIter: DoubleEndedIterator,
    {
""", """    pub(crate) fn extend_log_ids_from_same_leader(&mut self, new_log_ids: LeaderLogIds<CommittedLeaderIdOf>) {
""", ARG),
        ("""    pub(crate) fn extend_log_ids<LID, I>(&mut self, new_log_id: I)
    where
        LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>,
        I: IntoIterator<Item = LID>,
        <I as IntoIterator>::IntoIter: ExactSizeIterator,
    {
""", """    pub(crate) fn extend_log_ids<LID>(&mut self, new_log_id: Vec<LID>)
    where LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>
    {
""", ARG),
        ("""        for (i, ent) in entries.iter().enumerate() {
            let ref_log_id = ent.ref_log_id();

            if !self.has_log_id(ref_log_id.clone()) {
                crate::ports::openraft::shims::tracing::debug!("found conflicting log id at index {}: {}", i, ref_log_id);
                return i;
            }
        }
""", """        let mut i = 0;
        for ent in entries.iter() {
            let ref_log_id = ent.ref_log_id();

            if !self.has_log_id(ref_log_id.clone()) {
                crate::ports::openraft::shims::tracing::debug!("found conflicting log id at index {}: {}", i, ref_log_id);
                return i;
            }
            i += 1;
        }
""", LOOP)],
    ("openraft", "engine/handler/following_handler/mod.rs"): [
        ("    fn append_membership<'a>(&mut self, entries: impl DoubleEndedIterator<Item = &'a <C as crate::ports::openraft::RaftTypeConfig>::Entry>)\n    where <C as crate::ports::openraft::RaftTypeConfig>::Entry: 'a {\n",
         '    fn append_membership(&mut self, entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) {\n',
         'T4 (generic iterator argument: concrete collection)'),
        ('        self.append_membership(entries.iter());\n',
         '        self.append_membership(&entries);\n',
         'T4 (generic iterator argument: concrete collection)'),
        ("    fn last_two_memberships<'a>(entries: impl DoubleEndedIterator<Item = &'a <C as crate::ports::openraft::RaftTypeConfig>::Entry>) -> Vec<StoredMembershipOf>\n    where <C as crate::ports::openraft::RaftTypeConfig>::Entry: 'a {\n",
         '    fn last_two_memberships(entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) -> Vec<StoredMembershipOf> {\n',
         'T4 (generic iterator argument: concrete collection)'),
        ('        for ent in entries.rev() {\n            if let Some(m) = ent.get_membership() {\n                memberships.insert(0, StoredMembershipOf::new(Some(ent.log_id()), m));\n                if memberships.len() == 2 {\n                    break;\n                }\n            }\n        }\n',
         '        let mut i = entries.len();\n        while i > 0\n            invariant i <= entries.len(),\n            decreases i,\n        {\n            i -= 1;\n            let ent = &entries[i];\n            if let Some(m) = ent.get_membership() {\n                memberships.insert(0, StoredMembershipOf::new(Some(ent.log_id()), m));\n                if memberships.len() == 2 {\n                    break;\n                }\n            }\n        }\n',
         'T3 (iterator chain: explicit loop)'),
        ("        self.state.extend_log_ids(entries.iter().map(|ent| ent.ref_log_id()));\n",
         """        let mut ref_log_ids = Vec::new();
        for ent in entries.iter() {
            ref_log_ids.push(ent.ref_log_id());
        }
        self.state.extend_log_ids(ref_log_ids);
""", LOOP)],
    ("openraft", "engine/command_scheduler.rs"): [
        ('    pub(crate) fn merge_front_append_entries(&mut self) {\n',
         '    #[verifier::exec_allows_no_decreases_clause]\n    pub(crate) fn merge_front_append_entries(&mut self) {\n',
         'termination not proved: exec_allows_no_decreases_clause (ledger)'),
        ("                    entries.extend(next_entries);\n",
         "                    for entry in next_entries.into_iter() {\n                        entries.push(entry);\n                    }\n", LOOP)],
    ("openraft", "engine/handler/replication_handler/mod.rs"): [
        ('            if item.id == self.config.id {\n                continue;\n            }\n\n            let target = item.id.clone();\n            let t = item.next_send(self.state, MAX_ENTRIES_PER_PROBE);\n            crate::ports::openraft::shims::tracing::debug!("next send: target: {}, send: {:?}", target, t);\n\n            match t {\n                Ok(inflight) => {\n                    let leader_vote = self.leader.committed_vote.clone();\n                    Self::send_to_target(self.output, leader_vote, &target, inflight);\n                }\n                Err(e) => {\n                    crate::ports::openraft::shims::tracing::debug!("no data to replicate for node-{}: current inflight: {:?}", target, e,);\n                }\n            }\n',
         '            // [O2, T3] `continue` in a `for` loop (Verus): the rest of the body under the condition\n            if item.id != self.config.id {\n                let target = item.id.clone();\n                let t = item.next_send(self.state, MAX_ENTRIES_PER_PROBE);\n                crate::ports::openraft::shims::tracing::debug!("next send: target: {}, send: {:?}", target, t);\n\n                match t {\n                    Ok(inflight) => {\n                        let leader_vote = self.leader.committed_vote.clone();\n                        Self::send_to_target(self.output, leader_vote, &target, inflight);\n                    }\n                    Err(e) => {\n                        crate::ports::openraft::shims::tracing::debug!("no data to replicate for node-{}: current inflight: {:?}", target, e,);\n                    }\n                }\n            }\n',
         'T3 (`continue` in a for loop: body under the condition)'),
        ("        let learner_ids = em.learner_ids().collect::<Vec<_>>();\n", "        let learner_ids = em.learner_ids();\n", RET),
        ("""        for item in self.leader.progress.iter_mut_without_reorder() {
            if item.id != self.config.id {
""", """        let n = self.leader.progress.entries.len();
        for idx in 0..n {
            let item = &mut self.leader.progress.entries[idx];
            if item.id != self.config.id {
""", LOOP),
        ("""        for item in self.leader.progress.iter_mut_without_reorder() {
            // TODO: update matching should be done here for leader
""", """        let n = self.leader.progress.entries.len();
        for idx in 0..n {
            let item = &mut self.leader.progress.entries[idx];
            // TODO: update matching should be done here for leader
""", LOOP)],
    ("openraft", "membership/membership.rs"): [
        ('    fn compute_target_membership(self, change: ChangeMembers<NID, N>) -> Membership<NID, N> {\n',
         '    #[verifier::exec_allows_no_decreases_clause]\n    fn compute_target_membership(self, change: ChangeMembers<NID, N>) -> Membership<NID, N> {\n',
         'termination not proved: exec_allows_no_decreases_clause (ledger)'),
        ("        let member_ids = b.keys().cloned().collect::<BTreeSet<NID>>();\n",
         """        let mut member_ids = BTreeSet::<NID>::new();
        for k in b.keys() {
            member_ids.insert(k.clone());
        }
""", LOOP),
        # inside the (external) Display impl: `voter_ids` is a Vec now
        ("        let members = self.voter_ids().collect::<BTreeSet<_>>();\n",
         "        let members = self.voter_ids().into_iter().collect::<BTreeSet<_>>();\n", RET),
        ("""    pub fn new_with_defaults<T>(config: Vec<BTreeSet<NID>>, nodes: T) -> Self
    where
        T: IntoIterator<Item = NID>,
        N: Default,
    {
        let voter_nodes = config.iter().flatten().cloned().map(|x| (x, N::default())).collect::<BTreeMap<_, _>>();

        let nodes = Self::extend_nodes(nodes.into_iter().map(|x| (x, N::default())).collect(), &voter_nodes);
""", """    pub fn new_with_defaults(config: Vec<BTreeSet<NID>>, nodes: Vec<NID>) -> Self
    where N: Default
    {
        let mut voter_nodes = BTreeMap::<NID, N>::new();
        for c in config.iter() {
            for x in c.iter() {
                voter_nodes.insert(x.clone(), N::default());
            }
        }

        let mut node_map = BTreeMap::<NID, N>::new();
        for x in nodes.into_iter() {
            node_map.insert(x, N::default());
        }
        let nodes = Self::extend_nodes(node_map, &voter_nodes);
""", ARG),
        ("""    #[verifier::external_body]
    pub fn voter_ids(&self) -> impl Iterator<Item = NID> {
        self.configs.iter().flatten().cloned().collect::<BTreeSet<_>>().into_iter()
    }
""", """    pub fn voter_ids(&self) -> Vec<NID> {
        let mut ids = BTreeSet::<NID>::new();
        for c in self.configs.iter() {
            for id in c.iter() {
                ids.insert(id.clone());
            }
        }
        let mut v = Vec::<NID>::new();
        for id in ids.iter() {
            v.push(id.clone());
        }
        v
    }
""", RET),
        ("""    #[verifier::external_body]
    pub fn learner_ids(&self) -> impl Iterator<Item = NID> + '_ {
        self.nodes.keys().filter(|x| !self.is_voter(x)).cloned()
    }
""", """    pub fn learner_ids(&self) -> Vec<NID> {
        let mut v = Vec::<NID>::new();
        for x in self.nodes.keys() {
            if !self.is_voter(x) {
                v.push(x.clone());
            }
        }
        v
    }
""", RET),
        ("            let differing = self.configs[0].symmetric_difference(&other.configs[0]).count();\n",
         """            let mut differing = 0usize;
            for id in self.configs[0].iter() {
                if !other.configs[0].contains(id) {
                    differing += 1;
                }
            }
            for id in other.configs[0].iter() {
                if !self.configs[0].contains(id) {
                    differing += 1;
                }
            }
""", LOOP),
        ("""            let old_voter_ids = self.configs.iter().flatten().cloned().collect::<BTreeSet<_>>();
            let new_voter_ids = config.iter().flatten().cloned().collect::<BTreeSet<_>>();

            for node_id in old_voter_ids.difference(&new_voter_ids) {
                nodes.remove(node_id);
            }
""", """            let mut old_voter_ids = BTreeSet::<NID>::new();
            for c in self.configs.iter() {
                for id in c.iter() {
                    old_voter_ids.insert(id.clone());
                }
            }
            let mut new_voter_ids = BTreeSet::<NID>::new();
            for c in config.iter() {
                for id in c.iter() {
                    new_voter_ids.insert(id.clone());
                }
            }

            for node_id in old_voter_ids.iter() {
                if !new_voter_ids.contains(node_id) {
                    nodes.remove(node_id);
                }
            }
""", LOOP),
        ("            ChangeMembers::AddVoterIds(add_voter_ids) => Some(last.union(&add_voter_ids).cloned().collect()),\n",
         """            ChangeMembers::AddVoterIds(add_voter_ids) => {
                let mut ids = last.clone();
                for id in add_voter_ids.iter() {
                    ids.insert(id.clone());
                }
                Some(ids)
            }
""", LOOP),
        ("""                let add_voter_ids = add_voters.keys().cloned().collect::<BTreeSet<_>>();
                Some(last.union(&add_voter_ids).cloned().collect())
""", """                let mut ids = last.clone();
                for id in add_voters.keys() {
                    ids.insert(id.clone());
                }
                Some(ids)
""", LOOP),
        ("                Some(last.difference(&remove_voter_ids).cloned().collect())\n",
         """                let mut ids = BTreeSet::<NID>::new();
                for id in last.iter() {
                    if !remove_voter_ids.contains(id) {
                        ids.insert(id.clone());
                    }
                }
                Some(ids)
""", LOOP),
        ("""                for (node_id, node) in add_nodes.into_iter() {
                    this.nodes.entry(node_id).or_insert(node);
                }
""", """                for (node_id, node) in add_nodes.iter() {
                    if !this.nodes.contains_key(node_id) {
                        this.nodes.insert(node_id.clone(), node.clone());
                    }
                }
""", LOOP),
        ("""                for (node_id, node) in set_nodes.into_iter() {
                    this.nodes.insert(node_id, node);
                }
""", """                for (node_id, node) in set_nodes.iter() {
                    this.nodes.insert(node_id.clone(), node.clone());
                }
""", LOOP)],
    ("openraft", "membership/stored_membership.rs"): [
        ("""    #[verifier::external_body]
    pub fn voter_ids(&self) -> impl Iterator<Item = NID> {
        self.membership.voter_ids()
    }
""", """    pub fn voter_ids(&self) -> Vec<NID> {
        self.membership.voter_ids()
    }
""", RET),
        ("""    #[verifier::external_body]
    pub(crate) fn learner_ids(&self) -> impl Iterator<Item = NID> + '_ {
        self.membership.learner_ids()
    }
""", """    pub(crate) fn learner_ids(&self) -> Vec<NID> {
        self.membership.learner_ids()
    }
""", RET),
        ("    type Iter = std::collections::btree_set::IntoIter<NID>;\n\n", "", API),
        ("    fn ids(&self) -> Self::Iter {\n        self.membership.ids()\n", "    fn ids(&self) -> BTreeSet<NID> {\n        self.membership.ids()\n", API)],
    ("openraft", "membership/membership_impl_quorum_set.rs"): [
        ('        for config in &self.configs {\n',
         '        for config in self.configs.iter() {\n',
         'T3 (iterator chain: explicit loop)', 2),
        ("    type Iter = std::collections::btree_set::IntoIter<NID>;\n\n", "", API),
        ("""    fn ids(&self) -> Self::Iter {
        let mut ids = BTreeSet::new();
        for config in self.configs.iter() {
            ids.extend(config.iter().cloned());
        }
        ids.into_iter()
    }
""", """    fn ids(&self) -> BTreeSet<NID> {
        let mut ids = BTreeSet::new();
        for config in self.configs.iter() {
            for id in config.iter() {
                ids.insert(id.clone());
            }
        }
        ids
    }
""", API)],
    ("quorum-set", "quorum/quorum_set.rs"): [
        ("use std::sync::Arc;\n", "use std::collections::BTreeSet;\nuse std::sync::Arc;\n", API),
        ("    type Iter: Iterator<Item = Self::Id>;\n\n", "", API),
        ("    fn ids(&self) -> Self::Iter;\n", "    fn ids(&self) -> BTreeSet<Self::Id>;\n", API),
        ("    type Iter = T::Iter;\n\n", "", API),
        ("    fn ids(&self) -> Self::Iter {\n        self.as_ref().ids()\n", "    fn ids(&self) -> BTreeSet<Self::Id> {\n        self.as_ref().ids()\n", API)],
    ("quorum-set", "quorum/quorum_set_impl.rs"): [
        ("    fn is_quorum<'a, I>(&self, ids: I) -> bool\n    where\n        ID: 'a,\n        I: Iterator<Item = &'a ID> + Clone,\n    {\n        let mut count = 0;\n",
         "    #[verifier::exec_allows_no_decreases_clause]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n    where\n        ID: 'a,\n        I: Iterator<Item = &'a ID> + Clone,\n    {\n        let mut count = 0;\n",
         'termination not proved: exec_allows_no_decreases_clause (ledger)'),
        ("    type Iter = std::collections::btree_set::IntoIter<ID>;\n\n", "", API, 2),
        ("""        for id in self {
            if ids.clone().any(|candidate| candidate == id) {
""", """        for id in self.iter() {
            let mut found = false;
            let mut candidates = ids.clone();
            loop {
                match candidates.next() {
                    Some(candidate) => {
                        if candidate == id {
                            found = true;
                            break;
                        }
                    }
                    None => break,
                }
            }
            if found {
""", LOOP),
        ("    fn ids(&self) -> Self::Iter {\n        self.clone().into_iter()\n    }\n", "    fn ids(&self) -> BTreeSet<ID> {\n        self.clone()\n    }\n", API),
        ("""    fn ids(&self) -> Self::Iter {
        let mut ids = BTreeSet::new();
        for config in self {
            ids.extend(config.iter().cloned());
        }
        ids.into_iter()
    }
""", """    fn ids(&self) -> BTreeSet<ID> {
        let mut ids = BTreeSet::new();
        for config in self.iter() {
            for id in config.iter() {
                ids.insert(id.clone());
            }
        }
        ids
    }
""", API)],
    ("quorum-set", "quorum/quorum_intersection.rs"): [
        ("    let universe: BTreeSet<A::Id> = a.ids().chain(b.ids()).collect();\n",
         "    let universe: BTreeSet<A::Id> = a.ids().into_iter().chain(b.ids().into_iter()).collect();\n", API)],
    ("quorum-set", "progress/vec_progress.rs"): [
        ('    fn move_down(&mut self, index: usize) -> usize {\n',
         '    #[verifier::exec_allows_no_decreases_clause]\n    fn move_down(&mut self, index: usize) -> usize {\n',
         'termination not proved: exec_allows_no_decreases_clause (ledger)'),
        ("""    pub fn new(
        quorum_set: QS,
        learner_ids: impl IntoIterator<Item = Entry::Id>,
        mut default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> Self {
        let voter_ids = quorum_set.ids().collect::<BTreeSet<_>>();
        let learner_ids =
            learner_ids.into_iter().filter(|id| !voter_ids.contains(id)).collect::<BTreeSet<_>>();

        let mut entries = voter_ids.into_iter().map(&mut default_entry).collect::<Vec<_>>();

        let voter_count = entries.len();

        // Initial progress is not necessarily `Progress::default()`: sort voters
        // in descending progress order and find the greatest accepted value.
        entries.sort_by(|a, b| b.progress().cmp(a.progress()));
""", """    pub fn new(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> Self {
        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();
        Self::new_from(quorum_set, learner_ids, &mut no_old_entries, default_entry)
    }

    /// [O2, T3] `new`, with the entries kept from a previous progress passed in (`upgrade_quorum_set`
    /// used to pass them through a closure that mutated its captures, which Verus does not take).
    fn new_from(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        old: &mut BTreeMap<Entry::Id, Entry>,
        mut default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> Self {
        let voter_ids = quorum_set.ids();
        let mut learner_id_set = BTreeSet::<Entry::Id>::new();
        for id in learner_ids.into_iter() {
            if !voter_ids.contains(&id) {
                learner_id_set.insert(id);
            }
        }
        let learner_ids = learner_id_set;

        let mut entries = Vec::<Entry>::new();
        for id in voter_ids.iter() {
            entries.push(match old.remove(id) {
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }

        let voter_count = entries.len();

        // Initial progress is not necessarily `Progress::default()`: sort voters
        // in descending progress order and find the greatest accepted value.
        """ + G + """sort_by(&mut entries, |a, b| b.progress().cmp(a.progress()));
""", LOOP),
        ("        entries.extend(learner_ids.into_iter().map(default_entry));\n",
         """        for id in learner_ids.iter() {
            entries.push(match old.remove(id) {
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }
""", LOOP),
        ("        self.entries.iter().position(|item| item.id() == target)\n",
         """        let mut i = 0;
        for item in self.entries.iter() {
            if item.id() == target {
                return Some(i);
            }
            i += 1;
        }
        None
""", LOOP),
        # a generic collector over any `FromIterator` (no engine caller)
        ("    pub fn collect_mapped<F, T, C>(&self, f: F) -> C\n", "    #[verifier::external]\n    pub fn collect_mapped<F, T, C>(&self, f: F) -> C\n",
         "T9 (API conversion outside the verified region: external)"),
        # the mutable iterator is replaced at its two callers by an index loop; the method itself stays out
        ("    pub fn iter_mut_without_reorder(&mut self) -> IterMut<'_, Entry> {\n",
         "    #[verifier::external]\n    pub fn iter_mut_without_reorder(&mut self) -> IterMut<'_, Entry> {\n", LOOP),
        ("""    pub fn upgrade_quorum_set(
        self,
        quorum_set: QS,
        learner_ids: impl IntoIterator<Item = Entry::Id>,
        mut default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> Self {
        let mut old = self
            .entries
            .into_iter()
            .map(|entry| (entry.id().clone(), entry))
            .collect::<BTreeMap<_, _>>();

        let mut new_prog = Self::new(quorum_set, learner_ids, |id| {
            old.remove(&id).unwrap_or_else(|| default_entry(id))
        });
""", """    pub fn upgrade_quorum_set(
        self,
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> Self {
        let mut old = BTreeMap::<Entry::Id, Entry>::new();
        for entry in self.entries.into_iter() {
            old.insert(entry.id().clone(), entry);
        }

        let mut new_prog = Self::new_from(quorum_set, learner_ids, &mut old, default_entry);
""", LOOP)],
    ("openraft", "proposer/leader.rs"): [
        ('        self.last_quorum_acked_time().is_some_and(|acked| now < acked + leader_lease)\n',
         '        self.last_quorum_acked_time().is_some_and(|acked| now < crate::ports::openraft::shims::verus_glue::instant_add(acked, leader_lease))\n',
         'T11 (host operation through a glue function)'),
        ('        acked.is_none_or(|sending_time| now >= sending_time + min_interval)\n',
         '        acked.is_none_or(|sending_time| now >= crate::ports::openraft::shims::verus_glue::instant_add(sending_time, min_interval))\n',
         'T11 (host operation through a glue function)'),
        ("        learner_ids: impl IntoIterator<Item = <C as crate::ports::openraft::RaftTypeConfig>::NodeId>,\n",
         "        learner_ids: Vec<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,\n", ARG),
        ("        let learner_ids = learner_ids.into_iter().collect::<Vec<_>>();\n\n", "", ARG),
        ("        let progress = VecProgress::new(quorum_set.clone(), learner_ids.iter().cloned(), |id| {\n",
         "        let progress = VecProgress::new(quorum_set.clone(), learner_ids.clone(), |id| {\n", ARG),
        ("""        let mut got: BTreeSet<<C as crate::ports::openraft::RaftTypeConfig>::NodeId> = self
            .clock_progress
            .iter()
            .take(voter_count)
            .filter(|entry| entry.val.is_some_and(|acked_at| acked_at > min_acked_at))
            .map(|entry| entry.id.clone())
            .collect();
""", """        let mut got: BTreeSet<<C as crate::ports::openraft::RaftTypeConfig>::NodeId> = BTreeSet::new();
        let mut taken = 0;
        for entry in self.clock_progress.entries.iter() {
            if taken >= voter_count {
                break;
            }
            taken += 1;
            let acked_in_time = match entry.val {
                Some(acked_at) => acked_at > min_acked_at,
                None => false,
            };
            if acked_in_time {
                got.insert(entry.id.clone());
            }
        }
""", LOOP)],
    ("openraft", "proposer/candidate.rs"): [
        ("        learner_ids: impl IntoIterator<Item = <C as crate::ports::openraft::RaftTypeConfig>::NodeId>,\n",
         "        learner_ids: Vec<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,\n", ARG),
        ("            learner_ids: learner_ids.into_iter().collect::<Vec<_>>(),\n", "            learner_ids,\n", ARG),
        ("            progress: (VecProgress::new(quorum_set.clone(), [], IdVal::new_default)),\n",
         "            progress: (VecProgress::new(quorum_set.clone(), Vec::new(), IdVal::new_default)),\n", ARG)],
    # [T4] the term is `u64` at the type config (the other integer terms have no `RaftTerm` impl left)
    ("openraft", "vote/leader_id/leader_id_std.rs"): [
        # `PartialOrd for LeaderId` through `LeaderIdCompare::std<LID: RaftLeaderId>` is a dependency
        # cycle for Verus (`RaftLeaderId` asks `Self: PartialOrd`); the comparison is written in place
        ("        LeaderIdCompare::std(self, other)\n",
         """        match self.term.cmp(&other.term) {
            Ordering::Equal => {
                if self.voted_for == other.voted_for {
                    Some(Ordering::Equal)
                } else {
                    None
                }
            }
            cmp => Some(cmp),
        }
""", "T3 (trait-impl dependency cycle: comparison written in place)"),
        ("""    impl From<u32> for CommittedLeaderId<u32> {fn from(term: u32) -> Self {Self {term}}}
    impl From<u16> for CommittedLeaderId<u16> {fn from(term: u16) -> Self {Self {term}}}
    impl From<u8>  for CommittedLeaderId<u8>  {fn from(term: u8)  -> Self {Self {term}}}
    impl From<i64> for CommittedLeaderId<i64> {fn from(term: i64) -> Self {Self {term}}}
    impl From<i32> for CommittedLeaderId<i32> {fn from(term: i32) -> Self {Self {term}}}
    impl From<i16> for CommittedLeaderId<i16> {fn from(term: i16) -> Self {Self {term}}}
    impl From<i8>  for CommittedLeaderId<i8>  {fn from(term: i8)  -> Self {Self {term}}}
""", "", "T4 monomorphization (lines)")],
    ("openraft", "raft/message/vote.rs"): [
        ("""    pub fn new(vote: impl Borrow<VoteOf>, last_log_id: Option<LogIdOf>, granted: bool) -> Self {
        Self {
            vote: vote.borrow().clone(),
            vote_granted: granted,
            last_log_id: last_log_id.map(|x| x.borrow().clone()),
        }
    }
""", """    pub fn new(vote: &VoteOf, last_log_id: Option<LogIdOf>, granted: bool) -> Self {
        Self {
            vote: vote.clone(),
            vote_granted: granted,
            last_log_id,
        }
    }
""", "T4 (Borrow generic argument: a reference)")],
    ("openraft", "core/raft_core.rs"): [
        ("effective.voter_ids().count() == 1", "effective.voter_ids().len() == 1", RET)],
}

# Applied after T3_EXTRA (these texts are the result of the earlier rewrites). A set/map loop reads a
# vector snapshot bound before the loop (a temporary in the head is dropped early under the verus!
# for-loop desugaring).
T3_LATE = {('quorum-set', 'quorum/quorum_set_impl.rs'): [('        for id in self.iter() {\n', '        let self_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(self);\n        for id in self_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for id in config.iter() {\n', '            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);\n            for id in config_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)')], ('openraft', 'membership/membership_impl_quorum_set.rs'): [('            for id in config.iter() {\n', '            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);\n            for id in config_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)')], ('quorum-set', 'progress/vec_progress.rs'): [('        for id in voter_ids.iter() {\n', '        let voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&voter_ids);\n        for id in voter_ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('        for id in learner_ids.iter() {\n', '        let learner_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&learner_ids);\n        for id in learner_ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for entry in entries[..=i].iter() {\n                ids.push(entry.id().clone());\n            }\n', '            for j in 0..i + 1 {\n                ids.push(entries[j].id().clone());\n            }\n', 'T3 (iterator chain: explicit loop)'),
   ('                    for item in self.entries[0..=i].iter() {\n                        it.push(item.id().clone());\n                    }\n', '                    for j in 0..i + 1 {\n                        it.push(self.entries[j].id().clone());\n                    }\n', 'T3 (iterator chain: explicit loop)')], ('openraft', 'membership/membership.rs'): [('        for k in b.keys() {\n', '        let b_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&b);\n        for k in b_keys.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for x in c.iter() {\n', '            let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);\n            for x in c_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for id in c.iter() {\n', '            let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);\n            for id in c_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)', 3),
   ('        for id in ids.iter() {\n', '        let ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&ids);\n        for id in ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('        for x in self.nodes.keys() {\n', '        let node_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&self.nodes);\n        for x in node_keys.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('        for (k, v) in new.iter() {\n            if res.contains_key(k) {\n                continue;\n            }\n            res.insert(k.clone(), v.clone());\n        }\n', '        let new_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(new);\n        for kv in new_entries.iter() {\n            let k = &kv.0;\n            let v = &kv.1;\n            if !res.contains_key(k) {\n                res.insert(k.clone(), v.clone());\n            }\n        }\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('        for (node_id, node) in self.nodes.iter() {\n            let Some(other_node) = other.nodes.get(node_id) else {\n                continue;\n            };\n\n            if other_node != node {\n                return Some(node_id.clone());\n            }\n        }\n', '        let node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&self.nodes);\n        for kv in node_entries.iter() {\n            let node_id = &kv.0;\n            let node = &kv.1;\n            if let Some(other_node) = other.nodes.get(node_id) {\n                if other_node != node {\n                    return Some(node_id.clone());\n                }\n            }\n        }\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for id in self.configs[0].iter() {\n', '            let self_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&self.configs[0]);\n            for id in self_config_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for id in other.configs[0].iter() {\n', '            let other_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&other.configs[0]);\n            for id in other_config_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('            for node_id in old_voter_ids.iter() {\n', '            let old_voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&old_voter_ids);\n            for node_id in old_voter_ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for id in add_voter_ids.iter() {\n', '                let add_voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&add_voter_ids);\n                for id in add_voter_ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for id in add_voters.keys() {\n', '                let add_voter_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&add_voters);\n                for id in add_voter_keys.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for id in last.iter() {\n', '                let last_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&last);\n                for id in last_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for (node_id, node) in add_nodes.iter() {\n                    if !this.nodes.contains_key(node_id) {\n', '                let add_node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&add_nodes);\n                for kv in add_node_entries.iter() {\n                    let node_id = &kv.0;\n                    let node = &kv.1;\n                    if !this.nodes.contains_key(node_id) {\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for (node_id, node) in set_nodes.iter() {\n                    this.nodes.insert(node_id.clone(), node.clone());\n', '                let set_node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&set_nodes);\n                for kv in set_node_entries.iter() {\n                    let node_id = &kv.0;\n                    let node = &kv.1;\n                    this.nodes.insert(node_id.clone(), node.clone());\n', 'T11 (set/map iteration over a vector snapshot)'),
   ('                for node_id in remove_node_ids.iter() {\n', '                let remove_node_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&remove_node_ids);\n                for node_id in remove_node_ids_snap.iter() {\n', 'T11 (set/map iteration over a vector snapshot)')], ('openraft', 'engine/handler/replication_handler/mod.rs'): [('        for item in self.leader.progress.iter() {\n', '        for item in self.leader.progress.entries.iter() {\n', 'T3 (iterator chain: explicit loop)'),
   ('        let n = self.leader.progress.entries.len();\n        for idx in 0..n {\n', '        let n = self.leader.progress.entries.len();\n        for idx in 0..n\n            invariant self.leader.progress.entries.len() == n,\n        {\n', 'loop invariant (length of the indexed vector)', 2)]}

# Applied after T3_LATE: the closure-free progress API at its call sites, the overflow-free counters,
# and the trait method `set_progress`.
T3_LATE2 = {('quorum-set', 'progress/vec_progress.rs'): [('    fn update_progress_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>\n', "    // [O2] the closure-taking updates are kept for the tests; the engine's call sites are written out\n    #[verifier::external]\n    fn update_progress_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>\n", 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('    pub fn update_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>\n', '    #[verifier::external]\n    pub fn update_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('    pub fn update_data_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Data>\n', '    #[verifier::external]\n    pub fn update_data_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Data>\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('    pub fn reset_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry>\n', '    #[verifier::external]\n    pub fn reset_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry>\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('quorum-set', 'progress/vec_progress_entry.rs'): [('    fn progress_mut(&mut self) -> &mut Self::Progress;\n', '    fn progress_mut(&mut self) -> &mut Self::Progress;\n\n    /// [O2, T3] Set the progress value (the closure-free form of `*progress_mut() = v`).\n    fn set_progress(&mut self, progress: Self::Progress);\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.1\n    }\n', '    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.1\n    }\n\n    fn set_progress(&mut self, progress: Self::Progress) {\n        self.1 = progress;\n    }\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('quorum-set', 'progress/id_val.rs'): [('    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.val\n    }\n', '    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.val\n    }\n\n    fn set_progress(&mut self, progress: Self::Progress) {\n        self.val = progress;\n    }\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'progress/entry/mod.rs'): [('    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.matching\n    }\n', '    fn progress_mut(&mut self) -> &mut Self::Progress {\n        &mut self.matching\n    }\n\n    fn set_progress(&mut self, progress: Self::Progress) {\n        self.matching = progress;\n    }\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'engine/handler/replication_handler/mod.rs'): [('        let Some(quorum_accepted) = self.leader.progress.update_entry_with(&node_id, |entry| {\n            entry.new_updater(&*self.config).update_matching(log_id, inflight_id)\n        }) else {\n            // the node does not exist anymore\n            return;\n        };\n', '        // [O2, T3] `update_entry_with(&node_id, |entry| ..)` written out (no contract for a `&mut` closure)\n        self.leader.progress.count_update();\n        let index = match self.leader.progress.index(&node_id) {\n            Some(index) => index,\n            None => {\n                // the node does not exist anymore\n                return;\n            }\n        };\n        let prev_progress = self.leader.progress.entries[index].matching.clone();\n        self.leader.progress.entries[index].new_updater(&*self.config).update_matching(log_id, inflight_id);\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == node_id);\n        let quorum_accepted = self.leader.progress.update_at(index, prev_progress);\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('        self.leader.progress.reset_entry_with(&target, |entry| {\n            let mut updater = Updater::new(&*self.config, entry);\n            updater.update_conflicting(conflict.index(), inflight_id);\n        });\n', '        // [O2, T3] `reset_entry_with(&target, |entry| ..)` written out\n        let index = match self.leader.progress.index(&target) {\n            Some(index) => index,\n            None => {\n                return;\n            }\n        };\n        let prev_progress = self.leader.progress.entries[index].matching.clone();\n        {\n            let mut updater = Updater::new(&*self.config, &mut self.leader.progress.entries[index]);\n            updater.update_conflicting(conflict.index(), inflight_id);\n        }\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.progress.entries[index].id == target);\n        self.leader.progress.reset_at(index, prev_progress);\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('        let res = self.leader.progress.update_data_with(&target, |data| data.allow_log_reversion = allow);\n\n        if res.is_none() {\n', '        // [O2, T3] `update_data_with(&target, |data| ..)` written out\n        let index = self.leader.progress.index(&target);\n\n        if let Some(index) = index {\n            self.leader.progress.entries[index].data.allow_log_reversion = allow;\n        }\n\n        if index.is_none() {\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('                self.leader.progress.update_data_with(&target, |data| data.inflight = Inflight::None);\n', '                if let Some(index) = self.leader.progress.index(&target) {\n                    self.leader.progress.entries[index].data.inflight = Inflight::None;\n                }\n', 'spec/body rewrite for the exec obligations (O2 step 3)'),
   ('        if self\n            .leader\n            .progress\n            .update_data_with(&id, |data| {\n                // TODO: It should be self.state.last_log_id() but None is ok.\n                data.inflight = Inflight::probe(None, upto.clone(), inflight_id);\n            })\n            .is_some()\n        {\n            self.update_matching(id, upto, Some(inflight_id));\n        }\n', '        // [O2, T3] `update_data_with(&id, |data| ..).is_some()` written out\n        if let Some(index) = self.leader.progress.index(&id) {\n            // TODO: It should be self.state.last_log_id() but None is ok.\n            self.leader.progress.entries[index].data.inflight = Inflight::probe(None, upto.clone(), inflight_id);\n            self.update_matching(id, upto, Some(inflight_id));\n        }\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'raft_state/mod.rs'): [('        let mut i = 0;\n        for ent in entries.iter() {\n            let ref_log_id = ent.ref_log_id();\n', '        for i in 0..entries.len() {\n            let ent = &entries[i];\n            let ref_log_id = ent.ref_log_id();\n', 'T3 (equivalent rewrite: overflow-free counter)'),
   ('                return i;\n            }\n            i += 1;\n        }\n', '                return i;\n            }\n        }\n', 'T3 (equivalent rewrite: overflow-free counter)')], ('openraft', 'engine/handler/following_handler/mod.rs'): [('        let mut i = 0;\n        for m in memberships.into_iter() {\n            crate::ports::openraft::shims::tracing::debug!("apply membership config #{} from leader: {}", i, m);\n            self.state.membership_state.append(Arc::new(m));\n            i += 1;\n        }\n', '        for m in memberships.into_iter() {\n            crate::ports::openraft::shims::tracing::debug!("apply membership config from leader: {}", m);\n            self.state.membership_state.append(Arc::new(m));\n        }\n', 'T1 (the logged counter of a compiled-out log line)')], ('openraft', 'engine/command_scheduler.rs'): [('        let mut n = 0;\n', '        let mut n: u64 = 0;\n', 'T3 (equivalent rewrite: overflow-free counter)'),
   ('entries.len() as u64 + next_entries.len() as u64 <= max_entries', 'entries.len() as u128 + next_entries.len() as u128 <= max_entries as u128', 'T3 (equivalent rewrite: overflow-free counter)'),
   ('                    n += 1;\n', '                    n = n.wrapping_add(1);\n', 'T9 (diagnostics counter: wrapping_add)')], ('quorum-set', 'quorum/quorum_set_impl.rs'): [('        let mut count = 0;\n        let limit = self.len();\n        let self_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(self);\n        for id in self_snap.iter() {\n            let mut found = false;\n', '        // [O2, T3] `count` counts the matched voters (the original counted twice and compared with the\n        // size; `2c > n` is `c > n / 2`), overflow-free with its loop invariant\n        let mut count: usize = 0;\n        let limit = self.len();\n        let self_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(self);\n        for k in 0..self_snap.len()\n            invariant count <= k,\n        {\n            let id = &self_snap[k];\n            let mut found = false;\n', 'T3 (equivalent rewrite: overflow-free counter)'),
   ('            if found {\n                count += 2;\n                if count > limit {\n                    return true;\n                }\n            }\n', '            if found {\n                count += 1;\n                if count > limit / 2 {\n                    return true;\n                }\n            }\n', 'T3 (equivalent rewrite: overflow-free counter)')], ('openraft', 'membership/membership.rs'): [('            let mut differing = 0usize;\n            let self_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&self.configs[0]);\n            for id in self_config_snap.iter() {\n                if !other.configs[0].contains(id) {\n                    differing += 1;\n                }\n            }\n            let other_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&other.configs[0]);\n            for id in other_config_snap.iter() {\n                if !self.configs[0].contains(id) {\n                    differing += 1;\n                }\n            }\n            return differing <= 1;\n', '            // [O2, T3] the count stops at two (the result is `differing <= 1`): overflow-free\n            let mut differing = 0usize;\n            let self_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&self.configs[0]);\n            for id in self_config_snap.iter()\n                invariant differing <= 1,\n            {\n                if !other.configs[0].contains(id) {\n                    differing += 1;\n                    if differing > 1 {\n                        return false;\n                    }\n                }\n            }\n            let other_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&other.configs[0]);\n            for id in other_config_snap.iter()\n                invariant differing <= 1,\n            {\n                if !self.configs[0].contains(id) {\n                    differing += 1;\n                    if differing > 1 {\n                        return false;\n                    }\n                }\n            }\n            return differing <= 1;\n', 'T3 (equivalent rewrite: overflow-free counter)')]}

# Applied after T3_LATE2: saturating index arithmetic through the glue, the first level of the `wf`
# requirements (progress vectors), and the bound of `do_append_entries`.
T3_LATE3 = {('openraft', 'log_id/log_id_option_ext.rs'): [('            Some(log_id) => log_id.index() + 1,\n', '            Some(log_id) => crate::ports::openraft::shims::verus_glue::succ(log_id.index()),\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'log_id/log_index_option_ext.rs'): [('            Some(v) => v + 1,\n', '            Some(v) => crate::ports::openraft::shims::verus_glue::succ(*v),\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'log_id/option_raft_log_id_ext.rs'): [('            Some(log_id) => log_id.index() + 1,\n', '            Some(log_id) => crate::ports::openraft::shims::verus_glue::succ(log_id.index()),\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'vote/raft_term/raft_term_impls.rs'): [('impl RaftTerm for u64 {\n    fn next(&self) -> Self {\n        self + 1\n', 'impl RaftTerm for u64 {\n    fn next(&self) -> Self {\n        crate::ports::openraft::shims::verus_glue::succ(*self)\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'raft_state/mod.rs'): [('        self.last_inflight_id += 1;\n', '        self.last_inflight_id = crate::ports::openraft::shims::verus_glue::succ(self.last_inflight_id);\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'engine/leader_log_ids.rs'): [('            (self.last - self.first + 1) as usize\n', '            crate::ports::openraft::shims::verus_glue::succ(self.last - self.first) as usize\n', 'T9 (saturating index arithmetic; equal on every reachable value)'),
   ('            self.last + 1, // half-open: [start, end)\n', '            crate::ports::openraft::shims::verus_glue::succ(self.last), // half-open: [start, end)\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'proposer/leader.rs'): [('        let last = first + count as u64 - 1;\n', '        let last = crate::ports::openraft::shims::verus_glue::add_sat(first, count as u64 - 1);\n', 'T9 (saturating index arithmetic; equal on every reachable value)'),
   ('    // leader_id: Copy is feature gated\n    #[allow(clippy::clone_on_copy)]\n    pub(crate) fn new(\n', '    /// [O2] The two progress vectors are well formed (their voters are a prefix).\n    pub(crate) open spec fn wf(&self) -> bool {\n        self.progress.wf() && self.clock_progress.wf()\n    }\n\n    // leader_id: Copy is feature gated\n    #[allow(clippy::clone_on_copy)]\n    pub(crate) fn new(\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'proposer/candidate.rs'): [('    pub(crate) fn new(\n        starting_time: InstantOf,\n', '    /// [O2] The progress vector is well formed (its voters are a prefix).\n    pub(crate) open spec fn wf(&self) -> bool {\n        self.progress.wf()\n    }\n\n    pub(crate) fn new(\n        starting_time: InstantOf,\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'engine/handler/log_handler/mod.rs'): [('        if st.last_purged_log_id().next_index() + batch_size > purge_end {\n', '        if crate::ports::openraft::shims::verus_glue::add_sat(st.last_purged_log_id().next_index(), batch_size) > purge_end {\n', 'T9 (saturating index arithmetic; equal on every reachable value)'),
   ('        let log_id = self.state.log_ids.ref_at(purge_end - 1);\n', '        let log_id = self.state.log_ids.ref_at(crate::ports::openraft::shims::verus_glue::sub_sat(purge_end, 1));\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'progress/entry/mod.rs'): [('            let end = std::cmp::min(start + max_entries, last_next);\n', '            let end = std::cmp::min(crate::ports::openraft::shims::verus_glue::add_sat(start, max_entries), last_next);\n', 'T9 (saturating index arithmetic; equal on every reachable value)'),
   ('        let d = end - matching_next;\n', '        let d = crate::ports::openraft::shims::verus_glue::sub_sat(end, matching_next);\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'engine/log_id_list.rs'): [('            self.key_log_ids[i - 1].index() + 1\n', '            crate::ports::openraft::shims::verus_glue::succ(self.key_log_ids[i - 1].index())\n', 'T9 (saturating index arithmetic; equal on every reachable value)', 2),
   ('            self.key_log_ids[l - 2].index() + 1\n', '            crate::ports::openraft::shims::verus_glue::succ(self.key_log_ids[l - 2].index())\n', 'T9 (saturating index arithmetic; equal on every reachable value)')], ('openraft', 'engine/handler/following_handler/mod.rs'): [('    pub(crate) fn do_append_entries(&mut self, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) {\n', '    pub(crate) fn do_append_entries(&mut self, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)\n        requires entries.len() > 0,\n    {\n', 'spec/body rewrite for the exec obligations (O2 step 3)')], ('openraft', 'vote/ref_vote.rs'): [("    fn partial_cmp(&self, other: &RefVote<'a, LID>) -> Option<Ordering> {\n", "    // [O3] trusted residue: the 15-line body below is transcribed into `ref_vote_cmp_spec` (the order every\n    // caller sees through `PartialOrdSpecImpl`); Verus does not connect this impl's inherited postcondition\n    // to the specification for the lifetime-carrying type (probes 2026-10-06; the same body verifies in a\n    // standalone file), while callers do see it (probe var13)\n    #[verifier::external_body]\n    fn partial_cmp(&self, other: &RefVote<'a, LID>) -> Option<Ordering> {\n", 'O3 trusted residue (external_body with the reason)')]}
