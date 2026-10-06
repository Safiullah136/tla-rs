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
    ("openraft", "engine/handler/leader_handler/mod.rs"): [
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
        ("        self.state.extend_log_ids(entries.iter().map(|ent| ent.ref_log_id()));\n",
         """        let mut ref_log_ids = Vec::new();
        for ent in entries.iter() {
            ref_log_ids.push(ent.ref_log_id());
        }
        self.state.extend_log_ids(ref_log_ids);
""", LOOP)],
    ("openraft", "engine/command_scheduler.rs"): [
        ("                    entries.extend(next_entries);\n",
         "                    for entry in next_entries.into_iter() {\n                        entries.push(entry);\n                    }\n", LOOP)],
    ("openraft", "engine/handler/replication_handler/mod.rs"): [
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
        ("    type Iter = std::collections::btree_set::IntoIter<NID>;\n\n", "", API),
        ("""    fn ids(&self) -> Self::Iter {
        let mut ids = BTreeSet::new();
        for config in &self.configs {
            ids.extend(config.iter().cloned());
        }
        ids.into_iter()
    }
""", """    fn ids(&self) -> BTreeSet<NID> {
        let mut ids = BTreeSet::new();
        for config in &self.configs {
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
        for entry in self.clock_progress.iter() {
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
