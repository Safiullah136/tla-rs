# [O2 step 3] Whole-function rewrites for the exec obligations: the specification (`requires`/`ensures`,
# loop invariants, a `wf` predicate) and the closure-free forms of the progress vector. Applied after the
# text tables; each entry replaces the function (its attributes, signature and body; the doc comment above
# it stays) by name. Verus annotations are additions; where the body changes, the change is an equivalent
# rewrite (T3) and the ledger says so.

GLUE = "crate::ports::openraft::shims::verus_glue::"
LABEL = "spec/body rewrite for the exec obligations (O2 step 3)"

VEC_PROGRESS = [
("new", """    /// [O2] The voters are a prefix of `entries`.
    pub open spec fn wf(&self) -> bool {
        self.voter_count <= self.entries.len()
    }

    pub fn new(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
    {
        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();
        Self::new_from(quorum_set, learner_ids, &mut no_old_entries, default_entry)
    }"""),
("new_from", """    fn new_from(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        old: &mut BTreeMap<Entry::Id, Entry>,
        mut default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
    {
        let voter_ids = quorum_set.ids();
        let mut learner_id_set = BTreeSet::<Entry::Id>::new();
        for id in learner_ids.into_iter() {
            if !voter_ids.contains(&id) {
                learner_id_set.insert(id);
            }
        }
        let learner_ids = learner_id_set;

        let mut entries = Vec::<Entry>::new();
        let voter_ids_snap = """ + GLUE + """set_to_vec(&voter_ids);
        for id in voter_ids_snap.iter()
            invariant forall|id: Entry::Id| default_entry.requires((id,)),
        {
            entries.push(match old.remove(id) {
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }

        let voter_count = entries.len();

        // Initial progress is not necessarily `Progress::default()`: sort voters
        // in descending progress order and find the greatest accepted value.
        """ + GLUE + """sort_by(&mut entries, |a, b| b.progress().cmp(a.progress()));

        let mut quorum_accepted = Entry::Progress::default();
        for i in 0..voter_count {
            let mut ids: Vec<Entry::Id> = Vec::new();
            for j in 0..i + 1 {
                ids.push(entries[j].id().clone());
            }
            if quorum_set.is_quorum(ids.iter()) {
                quorum_accepted = entries[i].progress().clone();
                break;
            }
        }

        let learner_ids_snap = """ + GLUE + """set_to_vec(&learner_ids);
        for id in learner_ids_snap.iter()
            invariant
                entries.len() >= voter_count,
                forall|id: Entry::Id| default_entry.requires((id,)),
        {
            entries.push(match old.remove(id) {
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }

        Self {
            quorum_set,
            quorum_accepted,
            voter_count,
            entries,
            stat: Default::default(),
        }
    }"""),
("index", """    #[inline(always)]
    pub fn index(&self, target: &Entry::Id) -> (r: Option<usize>)
        requires crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
        ensures
            r is Some ==> r.unwrap() < self.entries.len() && self.entries[r.unwrap() as int].id_spec() == *target,
            r is None ==> forall|i: int| 0 <= i < self.entries.len() ==> #[trigger] self.entries[i].id_spec() != *target,
    {
        for i in 0..self.entries.len()
            invariant forall|j: int| 0 <= j < i ==> #[trigger] self.entries[j].id_spec() != *target,
        {
            if self.entries[i].id() == target {
                return Some(i);
            }
        }
        None
    }"""),
("move_up", """    #[inline(always)]
    fn move_up(&mut self, index: usize) -> (r: usize)
        requires index < old(self).entries.len(),
        ensures
            self.entries.len() == old(self).entries.len(),
            self.voter_count == old(self).voter_count,
            r <= index,
    {
        self.stat.move_count = self.stat.move_count.wrapping_add(1);
        for i in (0..index).rev()
            invariant
                self.entries.len() == old(self).entries.len(),
                self.voter_count == old(self).voter_count,
        {
            if self.entries[i].progress() < self.entries[i + 1].progress() {
                """ + GLUE + """vec_swap(&mut self.entries, i, i + 1);
            } else {
                return i + 1;
            }
        }

        0
    }"""),
("move_down", """    fn move_down(&mut self, index: usize) -> (r: usize)
        requires index < old(self).entries.len(),
        ensures
            self.entries.len() == old(self).entries.len(),
            self.voter_count == old(self).voter_count,
            r < self.entries.len(),
    {
        self.stat.move_count = self.stat.move_count.wrapping_add(1);
        let mut i = index;
        // [O2, T3] `i + 1 < self.entries.len()` holds whenever `i + 1 < self.voter_count` (the voters are a
        // prefix of the entries, kept by construction); the conjunct lets the bound be proved locally
        while i + 1 < self.voter_count
            && i + 1 < self.entries.len()
            && self.entries[i].progress() < self.entries[i + 1].progress()
            invariant
                self.entries.len() == old(self).entries.len(),
                self.voter_count == old(self).voter_count,
                i < self.entries.len(),
            decreases self.entries.len() - i,
        {
            """ + GLUE + """vec_swap(&mut self.entries, i, i + 1);
            i += 1;
        }

        i
    }"""),
("update_at", """    /// [O2, T3] The tail of `reset_entry_with` after the caller's own update of the entry (the closure
    /// argument is written out at the call sites, Verus having no contract for a `&mut` closure).
    pub fn reset_at(&mut self, index: usize, prev_progress: Entry::Progress) -> (r: usize)
        requires
            index < old(self).entries.len(),
            // [O3] the entry's progress has not grown past `prev_progress` (the reset moved it back)
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
        ensures self.entries.len() == old(self).entries.len(), r < self.entries.len(), self.voter_count == old(self).voter_count,
    {
        """ + GLUE + """debug_assert!(self.entries[index].progress() <= &prev_progress);

        // Learners are never reordered.
        let new_index =
            if index < self.voter_count && self.entries[index].progress() < &prev_progress {
                self.move_down(index)
            } else {
                index
            };

        self.debug_assert_progress_valid();
        new_index
    }

    /// [O2, T3] The update counter of `update_entry_with`.
    pub fn count_update(&mut self)
        ensures
            self.entries == old(self).entries,
            self.voter_count == old(self).voter_count,
            self.quorum_accepted == old(self).quorum_accepted,
            self.quorum_set == old(self).quorum_set,
    {
        self.stat.update_count = self.stat.update_count.wrapping_add(1);
    }

    pub fn update_at(&mut self, index: usize, prev_progress: Entry::Progress) -> &Entry::Progress
        requires
            index < old(self).entries.len(),
            // [O3] the entry's progress did not go backwards from `prev_progress`
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        ensures self.entries.len() == old(self).entries.len(), self.voter_count == old(self).voter_count,
    {
        """ + GLUE + """debug_assert!(self.entries[index].progress() >= &prev_progress,);

        // No change, return early
        if &prev_progress == self.entries[index].progress() {
            self.debug_assert_progress_valid();
            return &self.quorum_accepted;
        }

        // Learner does not grant a value.
        // And it won't be moved up to adjust the order.
        if index >= self.voter_count {
            self.debug_assert_progress_valid();
            return &self.quorum_accepted;
        }

        let prev_le_qa = prev_progress <= self.quorum_accepted;
        let new_gt_qa = self.entries[index].progress() > &self.quorum_accepted;

        // Sort and find the greatest value accepted by a quorum set.

        if new_gt_qa {
            let new_index = self.move_up(index);

            if prev_le_qa {
                // From high to low, find the max value that has constituted a quorum.
                // [O2, T3] the bound `min(voter_count, entries.len())` equals `voter_count` (the voters are
                // a prefix of the entries, kept by construction); it lets the index be proved locally
                let voter_end = if self.voter_count < self.entries.len() { self.voter_count } else { self.entries.len() };
                for i in new_index..voter_end
                    invariant
                        self.entries.len() == old(self).entries.len(),
                        self.voter_count == old(self).voter_count,
                {
                    let prog = self.entries[i].progress();

                    // No need to recalculate an already quorum-accepted value.
                    if prog <= &self.quorum_accepted {
                        break;
                    }

                    // Ids of the target that has value GE `entries[i]`
                    let mut it: Vec<Entry::Id> = Vec::new();
                    for j in 0..i + 1 {
                        it.push(self.entries[j].id().clone());
                    }

                    self.stat.is_quorum_count = self.stat.is_quorum_count.wrapping_add(1);

                    if self.quorum_set.is_quorum(it.iter()) {
                        self.quorum_accepted = prog.clone();
                        break;
                    }
                }
            }
        }

        self.debug_assert_progress_valid();
        &self.quorum_accepted
    }"""),
("update_progress", """    pub fn update_progress(
        &mut self,
        id: &Entry::Id,
        value: Entry::Progress,
    ) -> (r: Option<&Entry::Progress>)
        requires
            // [O3] the new value does not go backwards for the entry of `id`; the progress type's order is
            // specified and its clone is the identity (the previous value is cloned for the reorder)
            crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>(),
            forall|i: int| 0 <= i < self.entries.len() && #[trigger] self.entries[i].id_spec() == *id
                ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&value, &self.entries[i].progress_spec()) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        ensures
            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,
            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(),
    {
        // [O2, T3] `update_progress_with(id, |x| *x = value)` written out
        self.count_update();
        let index = self.index(id)?;
        let prev_progress = self.entries[index].progress().clone();
        self.entries[index].set_progress(value);
        """ + GLUE + """debug_assert!(self.entries[index].id() == id);
        Some(self.update_at(index, prev_progress))
    }"""),
("increase_to", """    pub fn increase_to(
        &mut self,
        id: &Entry::Id,
        value: Entry::Progress,
    ) -> (r: Option<&Entry::Progress>)
        requires
            // [O3] the progress type's order is specified and reflexive, its clone the identity
            crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            crate::ports::openraft::shims::verus_glue::order_reflexive::<Entry::Progress>(),
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>(),
        ensures
            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,
            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(),
    {
        // [O2, T3] `update_progress_with(id, |x| if value > *x { *x = value })` written out
        self.count_update();
        let index = self.index(id)?;
        let prev_progress = self.entries[index].progress().clone();
        if value > *self.entries[index].progress() {
            self.entries[index].set_progress(value);
        }
        """ + GLUE + """debug_assert!(self.entries[index].id() == id);
        Some(self.update_at(index, prev_progress))
    }"""),
("upgrade_quorum_set", """    pub fn upgrade_quorum_set(
        self,
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl FnMut(Entry::Id) -> Entry,
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
    {
        let mut old = BTreeMap::<Entry::Id, Entry>::new();
        for entry in self.entries.into_iter() {
            old.insert(entry.id().clone(), entry);
        }

        let mut new_prog = Self::new_from(quorum_set, learner_ids, &mut old, default_entry);

        new_prog.stat = self.stat;
        new_prog
    }"""),
]

FN_REPLACE = {
    ("quorum-set", "progress/vec_progress.rs"): VEC_PROGRESS,
}
