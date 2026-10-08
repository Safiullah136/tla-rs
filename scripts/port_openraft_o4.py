import re

# [O4] The ghost log and the coupling (docs/ghost-log/openraft/coupling.md). The instrumentation of the
# seeded files: pure additions (ghost fields, ghost-op calls, proof blocks, requires/ensures), checked
# by the diff-2 lint. The table runs last, after TO3 and the loop marks, so its entries match the final
# text; the lifted carrier's entries are keyed ("openraft-lift", <dest>). Exact-text entries
# (old, new, label[, count]), as in the O3 table.
L_GHOST = "O4 ghost state (a ghost field and its initialization: a pure addition)"
L_FRAME = "O4 ghost frame (`ensures state.gs == old(state).gs`, `out_frame`: a function that does not record leaves the ghost state and outputs no message)"
L_INV = "O4 contract (the coupling invariant at an entry point: requires/ensures)"
L_REC = "O4 recording (ghost-op calls and their proof blocks)"
L_Q = "O4-Q quorum specification (spec fn / proof fn / requires / ensures / loop invariants and proof blocks: a pure addition)"
L_PEND = "O4 pending row (the invariant trusted at a call from code not instrumented yet; coupling.md §9)"

GS = "crate::ports::openraft::coupling::gstate::GhostState"
G = "crate::ports::openraft::shims::verus_glue::"
CP = "crate::ports::openraft::coupling::"

# The campaign guards repeated by every election entry point (text after TO3).
ELECT_REQ = ("        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)\n"
             "            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)\n"
             "        ensures self.wf(), self.state.has_room(),\n")
ELECT_INV = ELECT_REQ.replace("requires self.wf(),", "requires self.inv(),").replace("ensures self.wf(),", "ensures self.inv(),")


def inv_header(fn_line):
    return (fn_line + "\n" + ELECT_REQ, fn_line + "\n" + ELECT_INV, L_INV)


def pending(n, cond, indent):
    return f"{indent}proof {{ {G}o4_pending({n}, {cond}); }}   // [O4, pending row {n}]\n"

O4 = {
    ("openraft", "raft_state/io_state/monotonic.rs"): [
        # [O4-4] the cluster commit keeps the greater value
        ('    pub(crate) fn value(&self) -> Option<&T> {\n',
         '    pub(crate) fn value(&self) -> (r: Option<&T>)\n        ensures match r { Some(x) => self.value == Some(*x), None => self.value is None },   // [O4-4]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn try_update(&mut self, new_value: T) -> Result<Option<T>, Option<&T>> {\n',
         '    pub(crate) fn try_update(&mut self, new_value: T) -> Result<Option<T>, Option<&T>>\n        ensures <Option<T> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> self.value == (if <Option<T> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(new_value), &old(self).value) == Some(core::cmp::Ordering::Greater) { Some(new_value) } else { old(self).value }),   // [O4-4] the greater value\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn try_update_option(&mut self, new_value: Option<T>) -> Result<Option<T>, Option<&T>> {\n',
         '    pub(crate) fn try_update_option(&mut self, new_value: Option<T>) -> Result<Option<T>, Option<&T>>\n        ensures <Option<T> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> self.value == (if <Option<T> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&new_value, &old(self).value) == Some(core::cmp::Ordering::Greater) { new_value } else { old(self).value }),   // [O4-4] the greater value\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "raft_state/io_state/log_io_id.rs"): [
        ('    pub(crate) fn to_committed_vote(&self) -> CommittedVoteOf {\n',
         '    pub(crate) fn to_committed_vote(&self) -> (r: CommittedVoteOf)\n        ensures r == self.committed_vote,   // [O4-4]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn last_log_id(&self) -> Option<&LogIdOf> {\n',
         '    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)\n        ensures match r { Some(x) => self.log_id == Some(*x), None => self.log_id is None },   // [O4-4]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "raft_state/io_state/io_id.rs"): [
        ('    pub(crate) fn to_committed_vote(&self) -> Option<CommittedVoteOf> {\n',
         '    pub(crate) fn to_committed_vote(&self) -> (r: Option<CommittedVoteOf>)\n        ensures r == (match *self { IOId::Vote(_) => None, IOId::Log(l) => Some(l.committed_vote) }),   // [O4-4]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "raft_state/io_state.rs"): [
        # [O4-4] the local commit's computation
        ('    pub(crate) fn calculate_local_committed(&mut self) -> Option<LogIdOf> {\n',
         '    pub(crate) fn calculate_local_committed(&mut self) -> (r: Option<LogIdOf>)\n        ensures *self == *old(self), r == crate::ports::openraft::coupling::fcommit::local_commit_spec(self.cluster_committed.value, self.log_progress.accepted),   // [O4-4]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn do_calculate_local_committed(&mut self) -> Option<LogIdOf> {\n',
         "    pub(crate) fn do_calculate_local_committed(&mut self) -> (r: Option<LogIdOf>)\n        ensures *self == *old(self), r == crate::ports::openraft::coupling::fcommit::local_commit_spec(self.cluster_committed.value, self.log_progress.accepted),   // [O4-4]\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); }   // [O4-4] `min`'s order\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "raft_state/mod.rs"): [
        ("    pub progress_id_gen: SharedIdGenerator,\n}\n",
         "    pub progress_id_gen: SharedIdGenerator,\n\n"
         "    /// [O4] The ghost state: the ghost log, the shadow log and the spec's records (coupling.md §1).\n"
         f"    pub gs: {GS},\n}}\n", L_GHOST),
        ("            progress_id_gen: Default::default(),\n        }\n",
         f"            progress_id_gen: Default::default(),\n            gs: {GS}::new(),   // [O4]\n        }}\n", L_GHOST),
        ("        ensures self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.log_ids.wf(), self.log_ids.last_spec() == Some(crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.last })\n",
         "        ensures self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.log_ids.wf(), self.log_ids.last_spec() == Some(crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.last }),\n"
         "            self.log_ids.purged == old(self).log_ids.purged,   // [O4] the leaders at the indices\n"
         "            self.log_ids.keeps_leaders(old(self).log_ids), self.log_ids.new_range_at(old(self).log_ids.last_index_view(), new_log_ids.last as int, new_log_ids.committed_leader_id),\n"
         "            old(self).log_ids.last_spec() is Some ==> self.log_ids.at_view(0) == old(self).log_ids.at_view(0),   // [O4-4]\n", L_INV),
        ("    pub(crate) fn update_local_committed(&mut self, committed: &Option<LogIdOf>)\n        requires self.commit_ok(*committed),\n",
         "    pub(crate) fn update_local_committed(&mut self, committed: &Option<LogIdOf>)\n        requires self.commit_ok(*committed),\n"
         "        ensures   // [O4-3] the local committed id moves up to `committed`, if greater; the log and the vote stay\n"
         "            self.io_state.apply_progress.accepted == (if crate::ports::openraft::coupling::quorum::p_gt(*committed, old(self).io_state.apply_progress.accepted) { *committed } else { old(self).io_state.apply_progress.accepted }),\n"
         "            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,\n"
         "            self.io_state.cluster_committed == old(self).io_state.cluster_committed, self.progress_id_gen == old(self).progress_id_gen,\n", L_Q),
        ("    fn ref_log_id(&self, index: u64) -> Option<RefLogIdOf<'_>> {\n        self.log_ids.ref_at(index)\n    }\n",
         "    open spec fn ref_view(&self, index: u64) -> Option<LogIdOf> { self.log_ids.at_view(index as int) }   // [O4-4]\n"
         "    open spec fn reader_ok(&self) -> bool { self.log_ids.wf() && self.log_ids.last_index_view() < u64::MAX }\n\n"
         "    fn ref_log_id(&self, index: u64) -> (r: Option<RefLogIdOf<'_>>)\n"
         "        ensures self.reader_ok() ==> match r { Some(x) => self.ref_view(index) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.ref_view(index) is None },\n"
         "    {\n        self.log_ids.ref_at(index)\n    }\n", L_Q),
        ("self.purge_upto == old(self).purge_upto, self.snapshot_meta == old(self).snapshot_meta\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        self.log_ids.extend(new_log_id)\n",
         "self.purge_upto == old(self).purge_upto, self.snapshot_meta == old(self).snapshot_meta,\n"
         "            self.log_ids.purged == old(self).log_ids.purged,   // [O4-4]\n"
         "            crate::ports::openraft::coupling::view::consecutive_after(old(self).log_ids, new_log_id@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))) ==> crate::ports::openraft::coupling::view::extended_view(old(self).log_ids, self.log_ids, new_log_id@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))),\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        self.log_ids.extend(new_log_id)\n", L_Q),
        # [O4-4] the first entry whose id is not present
        ("    pub(crate) fn first_conflicting_index<Ent>(&self, entries: &[Ent]) -> usize\n",
         "    pub(crate) fn first_conflicting_index<Ent>(&self, entries: &[Ent]) -> (r: usize)\n", L_Q),
        ("    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let l = entries.len();\n",
         "        ensures r <= entries.len(),   // [O4-4] the first entry whose id is not present\n"
         "            self.reader_ok() ==> forall|j: int| 0 <= j < r ==> crate::ports::openraft::coupling::follow::present_at(*self, (#[trigger] entries@[j]).log_id_spec()),\n"
         "            (self.reader_ok() && r < entries.len()) ==> !crate::ports::openraft::coupling::follow::present_at(*self, entries@[r as int].log_id_spec()),\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let l = entries.len();\n", L_Q),
        ("        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let l = entries.len();\n\n        for i in 0..entries.len() {\n",
         "        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let l = entries.len();\n\n"
         "        for i in 0..entries.len()\n            invariant self.reader_ok() ==> forall|j: int| 0 <= j < i ==> crate::ports::openraft::coupling::follow::present_at(*self, (#[trigger] entries@[j]).log_id_spec()),   // [O4-4]\n        {\n", L_Q),
        # [O4-4] accept_log_io keeps the greater io
        ('            self.io_state.apply_progress == old(self).io_state.apply_progress, self.io_state.snapshot == old(self).io_state.snapshot,\n    {\n        let curr_accepted = self.log_progress().accepted().cloned();\n',
         '            self.io_state.apply_progress == old(self).io_state.apply_progress, self.io_state.snapshot == old(self).io_state.snapshot,\n            self.io_state.log_progress.accepted == (if <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(accepted), &old(self).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(accepted) } else { old(self).io_state.log_progress.accepted }), self.io_state.cluster_committed == old(self).io_state.cluster_committed,   // [O4-4] the greater io\n    {\n        let curr_accepted = self.log_progress().accepted().cloned();\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        # [O4-4 (d)] the follower's commit
        ('    pub(crate) fn update_committed(&mut self, cluster_committed: LogIOId) {\n',
         '    pub(crate) fn update_committed(&mut self, cluster_committed: LogIOId)\n        ensures   // [O4-4] the cluster commit keeps the greater value; the local commit moves up to the computed one\n            self.io_state.cluster_committed.value == crate::ports::openraft::coupling::fcommit::cc_after(old(self).io_state.cluster_committed.value, cluster_committed),\n            self.io_state.apply_progress.accepted == (if crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted), old(self).io_state.apply_progress.accepted) { crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted) } else { old(self).io_state.apply_progress.accepted }),\n            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        &&& self.log_below_vote()\n    }\n',
         "        &&& self.log_below_vote()\n        &&& self.cc_le()   // [O4-4 (d)] the cluster commit's vote is at most the vote (every write is at the current vote, which only grows)\n    }\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            self.io_state.cluster_committed == old(self).io_state.cluster_committed, self.progress_id_gen == old(self).progress_id_gen,\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        proof { if let (Some(a), Some(c))',
         '            self.io_state.cluster_committed == old(self).io_state.cluster_committed, self.progress_id_gen == old(self).progress_id_gen,\n            !crate::ports::openraft::coupling::quorum::p_gt(*committed, old(self).io_state.apply_progress.accepted) ==> self.membership_state == old(self).membership_state,   // [O4-4 (d)] nothing moves\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        proof { if let (Some(a), Some(c))', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,\n    {\n        crate::ports::openraft::shims::tracing::debug!(\n            "{}: leader_committed',
         '            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,\n            !crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted), old(self).io_state.apply_progress.accepted) ==> self.membership_state == old(self).membership_state,   // [O4-4 (d)] nothing moves\n    {\n        crate::ports::openraft::shims::tracing::debug!(\n            "{}: leader_committed', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('r.last_log_id == self.log_ids.last_spec()\n    {\n',
         "r.last_log_id == self.log_ids.last_spec(),\n            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-6] a new leader's voters match nothing\n    {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('self.io_state == old(self).io_state, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto,\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        self.log_ids.purge(upto);\n',
         'self.io_state == old(self).io_state, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto,\n            *self == (RaftState { log_ids: self.log_ids, ..*old(self) }),   // [O4-5] only the log ids\n            (old(self).log_ids.wf() && old(self).log_ids.last_index_view() < u64::MAX) ==> (\n                ((old(self).log_ids.purged matches Some(p) && upto.index <= p.index) ==> self.log_ids == old(self).log_ids)\n                && ((old(self).log_ids.at_view(upto.index as int) == Some(*upto) && !(old(self).log_ids.purged matches Some(p) && upto.index <= p.index))\n                    ==> crate::ports::openraft::coupling::view::purged_by(old(self).log_ids, self.log_ids, *upto))),   // [O4-5]\n            ((upto.index as int) > old(self).log_ids.last_index_view() || old(self).log_ids.last_spec() is None) ==> (self.log_ids.purged == Some(*upto) && self.log_ids.key_log_ids@.len() == 0),   // [O4-5] past the last id\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }\n        let ghost l0 = self.log_ids;   // [O4-5]\n        proof { if l0.wf() && l0.at_view(upto.index as int) == Some(*upto) { reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::view::lemma_at_view_beyond(l0); } }   // [O4-5]\n        self.log_ids.purge(upto);\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ("            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-6] a new leader's voters match nothing\n",
         "            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-6] a new leader's voters match nothing\n            self.log_ids.last_spec() is Some ==> crate::ports::openraft::coupling::read::noop_new(*self, r.noop_log_id),   // [O4-7] the blank entry\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "engine/engine_impl.rs"): [
        ("self.candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf(),\n    {\n        let now",
         "self.candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf() && c.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] an empty tally\n"
         f"            self.candidate matches Some(c) && {CP}view::qs_static(c.progress.quorum_set, self.state.universe()) && c.quorum_set == c.progress.quorum_set,   // [O4-3] the static voters\n    {{\n        let now", L_Q),
        # [O4-2] Pre-Vote: the reply is the commit share at 0/0; the requester adopts a higher vote (LStepDown)
        ("    pub(crate) fn handle_pre_vote_req(&mut self, req: VoteRequest) -> VoteResponse\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n",
         "    pub(crate) fn handle_pre_vote_req(&mut self, req: VoteRequest) -> (r: VoteResponse)\n        requires self.inv(), self.state.has_room(),\n"
         f"        ensures self.inv(), self.state.has_room(), {CP}gstate::recorded(self.state.glog(), {CP}view::prevote_resp_view(self.state.universe(), r)),   // E1: the reply is recorded\n"
         "    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        let ghost pre = *self;   // [O4]\n", L_INV),
        ("            crate::ports::openraft::shims::tracing::info!(\"reject pre-vote-request: leader lease has not yet expired\");\n            return VoteResponse::new(",
         "            crate::ports::openraft::shims::tracing::info!(\"reject pre-vote-request: leader lease has not yet expired\");\n            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0\n            return VoteResponse::new(", L_REC),
        ("            crate::ports::openraft::shims::tracing::info!(\"reject pre-vote-request: quorum-ack lease has not yet expired\");\n            return VoteResponse::new(",
         "            crate::ports::openraft::shims::tracing::info!(\"reject pre-vote-request: quorum-ack lease has not yet expired\");\n            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0\n            return VoteResponse::new(", L_REC),
        ("            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n\n        // Whether this node *would* grant",
         "            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0\n            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n\n        // Whether this node *would* grant", L_REC),
        ("        let granted = req.vote.as_ref_vote() >= self.state.vote_ref().as_ref_vote();\n        VoteResponse::new(",
         "        let granted = req.vote.as_ref_vote() >= self.state.vote_ref().as_ref_vote();\n        self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0\n        VoteResponse::new(", L_REC),
        ("    pub(crate) fn handle_pre_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n        requires self.wf(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n           \n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n",
         "    pub(crate) fn handle_pre_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n"
         "        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n"
         "            self.vote_resp_ok(target, resp),   // [K row 32] a well-formed reply from another node\n"
         "        ensures self.inv(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        let ghost pre = *self;   // [O4]\n", L_INV),
        ("            VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();\n        }\n    }\n",
         "            VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();\n"
         f"            proof {{ {G}lemma_ref_vote_order(resp.vote.leader_id, resp.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }}   // [O4] a greater reply names another node (K row 32)\n"
         f"            self.ghost_adopt_vote(Ghost(pre), Ghost(target), Ghost(resp), Ghost({CP}view::prevote_resp_view(pre.state.universe(), resp)));   // [O4] LStepDown on a higher vote, else nothing\n"
         "        }\n    }\n", L_REC),
        # [O4-2] the vote response: LReceiveVoteGranted, or LStepDown on a higher vote
        ("    pub(crate) fn handle_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n",
         "    pub(crate) fn handle_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)\n"
         "        requires self.inv(), self.state.has_room(), self.vote_resp_ok(target, resp),   // [K row 32] a well-formed vote response from another node\n"
         "        ensures self.inv(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n"
         "        let ghost pre = *self;   // [O4]\n", L_INV),
        ("            let quorum_granted = candidate.grant_by(&target);\n            if quorum_granted {\n                crate::ports::openraft::shims::tracing::info!(\"a quorum granted my vote\");\n",
         "            let quorum_granted = candidate.grant_by(&target);\n            self.ghost_vote_granted(Ghost(pre), Ghost(target), Ghost(resp));   // [O4] LReceiveVoteGranted\n"
         "            if quorum_granted {\n                crate::ports::openraft::shims::tracing::info!(\"a quorum granted my vote\");\n", L_REC),
        ("        // Update if resp.vote is greater.\n        VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();\n    }\n",
         "        // Update if resp.vote is greater.\n        VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();\n"
         "        self.ghost_vote_resp_reject(Ghost(pre), Ghost(target), Ghost(resp));   // [O4] LStepDown on a higher vote, else nothing\n    }\n", L_REC),
        # [O4-2] the election won: LBecomeLeader, then the blank entry (LClientRequest)
        ("    fn establish_leader(&mut self)\n        requires self.wf(), self.state.has_room(), self.candidate is Some,\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n",
         "    fn establish_leader(&mut self)\n        requires self.inv(), self.state.has_room(), self.candidate is Some,\n"
         "            self.candidate.unwrap().progress.quorum_accepted == true,   // [O4-Q] called only once the tally's quorum value is `true`\n"
         "        ensures self.inv(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n"
         "        let ghost pre = *self;   // [O4]\n", L_INV),
        ("        // There may already be a Leader with higher vote\n        if !established { return }\n",
         "        // There may already be a Leader with higher vote\n        if !established { return }\n\n"
         "        // [O4] (ghost) the election is won: LBecomeLeader\n"
         "        proof { pre.lemma_tally_quorum(); }   // [O4-Q] the tally's quorum is the spec's majority\n"
         f"        proof {{ {G}boundary_row(31, pre.state.log_ids.last_spec() is Some); }}   // [O4, boundary row 31] the winner holds a log\n"
         "        self.ghost_become_leader(Ghost(pre));\n        proof { RaftState::lemma_wf_gs(&pre.state, &self.state); }   // [O4] a ghost-only change keeps the state's invariant\n        let ghost mid = *self;   // [O4]\n", L_REC),
        ("        ReplicationHandler::rebuild_replication_streams(&mut self.config, leader, &mut self.state, &mut self.output, true);\n\n        // Before sending any log, update the vote.\n",
         "        ReplicationHandler::rebuild_replication_streams(&mut self.config, leader, &mut self.state, &mut self.output, true);\n        let ghost o1 = self.output;   // [O4]\n\n        // Before sending any log, update the vote.\n", L_REC),
        ("        crate::ports::openraft::shims::verus_glue::debug_assert!(_res.is_ok(), \"commit vote cannot fail but: {:?}\", _res);\n",
         "        crate::ports::openraft::shims::verus_glue::debug_assert!(_res.is_ok(), \"commit vote cannot fail but: {:?}\", _res);\n        let ghost o2 = self.output;   // [O4]\n", L_REC),
        ("        LeaderHandler::leader_append_entries(&mut self.config, leader, &mut self.state, &mut self.output, vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);\n    }\n",
         "        LeaderHandler::leader_append_entries(&mut self.config, leader, &mut self.state, &mut self.output, vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);\n"
         "        // [O4] (ghost) the leader's blank entry: LClientRequest\n"
         f"        let ghost es = seq![crate::protocol::RaftOR::types::LLogEntry {{ term: crate::protocol::RaftOR::ghost_log::replay(self.state.glog()).current_term, value: {CP}leader::payload_value(<crate::ports::openraft::type_config::alias::PayloadOf as crate::ports::openraft::entry::RaftPayload>::blank_spec()), change: crate::protocol::RaftOR::types::LConfChange::NoChange }}];\n"
         "        let ghost pre_rec = *self;\n"
         "        self.state.record_client_requests(Ghost(es));\n"
         "        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.state.universe(), self.config.id); }\n"
         "        self.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)\n"
         "        proof { Engine::lemma_wf_ghost_only(&pre_rec, self); Engine::lemma_out_frame_trans(mid.output, o1, o2); Engine::lemma_out_frame_trans(mid.output, o2, self.output); mid.lemma_append_coupled(*self, es); }\n"
         "    }\n", L_REC),
        # [O4-2] the campaign: elect / elect_by_leadership_transfer / do_elect close LFlush and LTimeout; pre_elect
        # is invisible (S1) and keeps the invariant up to its election
        inv_header("    pub(crate) fn elect(&mut self)"),
        inv_header("    pub(crate) fn elect_by_leadership_transfer(&mut self)"),
        inv_header("    fn do_elect(&mut self, leadership_transfer: bool)"),
        inv_header("    pub(crate) fn pre_elect(&mut self)"),
        ("        proof { assert(Engine::candidate_wf(self.candidate, self.state, self.config.id)) by { reveal(RaftState::wf); } }   // [O3] the candidate holds the new vote\n\n        self.output.push_command(Command::SendVote {\n",
         "        proof { assert(Engine::candidate_wf(self.candidate, self.state, self.config.id)) by { reveal(RaftState::wf); } }   // [O3] the candidate holds the new vote\n"
         "        let ghost out_mid = self.output;   // [O4]\n"
         "        let ghost req_g = VoteRequest { vote: new_vote, last_log_id, leadership_transfer };   // [O4]\n\n"
         "        self.output.push_command(Command::SendVote {\n", L_REC),
        ("        // An election attempt supersedes any in-flight Pre-Vote round.\n        self.pre_candidate = None;\n",
         "        let ghost pre = *self;   // [O4]\n        // An election attempt supersedes any in-flight Pre-Vote round.\n        self.pre_candidate = None;\n", L_REC),
        ("        ServerStateHandler::update_server_state_if_changed(&self.config, &mut self.state);\n    }\n\n    /// Start a Pre-Vote round.\n",
         "        ServerStateHandler::update_server_state_if_changed(&self.config, &mut self.state);\n"
         "        // [O4] (ghost) the campaign: LFlush to the whole log first (K row 28: the vote request leaves after the vote's IO,\n"
         "        // which completes after every earlier log IO, so the log it offers is durable), then LTimeout at the new vote's term\n"
         "        proof { pre.lemma_campaign_guards(new_term); }\n"
         "        let ghost mid = *self;\n"
         "        self.state.ghost_flush_all();\n"
         f"        self.state.ghost_campaign(Ghost({CP}rank::enc(self.state.universe(), new_term, self.config.id)));\n"
         "        proof { Engine::lemma_wf_ghost_only(&mid, self); pre.lemma_campaign_coupled(*self, new_term, out_mid, req_g); }\n"
         "    }\n\n    /// Start a Pre-Vote round.\n", L_REC),
        ("    pub(crate) fn handle_vote_req(&mut self, req: VoteRequest) -> VoteResponse\n        requires self.wf(), self.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n",
         "    pub(crate) fn handle_vote_req(&mut self, req: VoteRequest) -> (r: VoteResponse)\n"
         "        requires self.inv(), self.state.has_room(), self.vote_req_ok(req),   // [K row 29] a well-formed vote request from another node\n"
         f"        ensures self.inv(), self.state.has_room(), {CP}gstate::recorded(self.state.glog(), {CP}view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id)),   // E1: the reply is recorded\n"
         "    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        let ghost pre = *self;   // [O4]\n", L_INV),
        ("                return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n            }\n        }\n\n        // A Leader never renews",
         "                self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote\n                return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n            }\n        }\n\n        // A Leader never renews", L_REC),
        ("            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n        }\n        }\n\n        // The first step is to check log.",
         "            self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote\n            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n        }\n        }\n\n        // The first step is to check log.", L_REC),
        ("            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n\n        // Then check vote just as it does for every incoming event.",
         "            self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote\n            return VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);\n        }\n\n        // Then check vote just as it does for every incoming event.", L_REC),
        ("        VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), res.is_ok())\n    }\n",
         "        self.ghost_vote_req(Ghost(pre), Ghost(req), res.is_ok());   // [O4] LStepDown + LGrantVote, or LRejectVote\n"
         "        VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), res.is_ok())\n    }\n", L_REC),
        ("            self.state.progress_id_gen.clone(),\n        ));\n\n    }\n\n    /// Create a new pre-candidate",
         "            self.state.progress_id_gen.clone(),\n        ));\n"
         "        proof { crate::ports::openraft::coupling::quorum::lemma_clone_qs(); crate::ports::openraft::shims::verus_glue::boundary_row(30, crate::ports::openraft::coupling::view::qs_static(self.candidate.unwrap().progress.quorum_set, self.state.universe())); }   // [O4, boundary row 30] static voters: the effective membership has a configuration that is the universe\n\n    }\n\n    /// Create a new pre-candidate", L_Q),
        # [O4-4] the follower's side of an AppendEntries request (coupling.md §2.8)
        ("        requires self.wf(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n        ensures r is Ok ==> self.state.io_state.log_progress.accepted is Some\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, vote)?;\n",
         "        requires self.inv(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n            self.ae_req_ok(*vote, segment),   // [O4-4, K row 36] a well-formed request (coupling.md §10)\n        ensures r is Ok ==> self.state.io_state.log_progress.accepted is Some,\n            self.inv_owed(*vote), crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output),   // [O4-4] the commit step at the request's vote is owed (coupling.md §2.9)\n            self.config == old(self).config, self.state.gs.universe == old(self).state.gs.universe, crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, true, self.state.vote.data.leader_id, self.state.vote.data.committed)),   // [O4-4 (d)] the request's vote is at most the vote now\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        let ghost pre = *self;   // [O4-4]\n        let ghost seg = segment;   // [O4-4]\n        proof { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }   // [O4-4 (d)]\n        match VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, vote) {   // [O4-4, T3] `?` written out: the early return carries the refusal's record\n            Ok(()) => {}   // [O4-4, T3]\n            Err(e) => { self.ghost_ae_low_vote(Ghost(pre), Ghost(*vote), Ghost(seg)); proof { self.lemma_inv_owed(*vote); } return Err(From::from(e)); }   // [O4-4, T3] LRejectAppendEntries: a lower term\n        }\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        self.ghost_ae_vote(Ghost(pre), Ghost(*vote), Ghost(crate::ports::openraft::coupling::follow::first_comp(pre.state.universe(), *vote, seg)));   // [O4-4] LStepDown when the term rises\n        let ghost mid = *self;   // [O4-4]\n        proof { reveal(RaftState::wf); reveal(RaftState::cc_agree_at); reveal(RaftState::cc_prev_at); assert(Self::append_request_ok(mid.state, seg) && mid.ae_req_ok(*vote, seg) && mid.state.reader_ok()); assert(mid.state.io_state.apply_progress.accepted matches Some(c) ==> (c.index as int) < u64::MAX); }   // [O4-4] the request against the state that follows its vote\n", 'T3 (`?` written out, its early return carrying a recording) and O4 contract/recording'),
        ('        FollowingHandler::ensure_log_consecutive(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id.as_ref())?;\n',
         "        match FollowingHandler::ensure_log_consecutive(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id.as_ref()) {   // [O4-4, T3] `?` written out: the early return carries the refusal's record\n            Ok(()) => {}   // [O4-4, T3]\n            Err(e) => { self.ghost_ae_conflict(Ghost(mid), Ghost(*vote), Ghost(seg)); proof { Engine::lemma_out_frame_trans(pre.output, mid.output, self.output); self.lemma_inv_owed(*vote); } return Err(e); }   // [O4-4, T3] LRejectAppendEntries: the prev conflicts\n        }\n        let ghost o1 = self.output;   // [O4-4]\n", 'T3 (`?` written out, its early return carrying a recording)'),
        ('        FollowingHandler::append_entries(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id, segment.entries);\n\n        Ok(last)\n',
         '        FollowingHandler::append_entries(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id, segment.entries);\n        proof { Engine::lemma_out_frame_trans(mid.output, o1, self.output); }   // [O4-4]\n        self.ghost_ae_accept(Ghost(mid), Ghost(*vote), Ghost(seg));   // [O4-4] LFollowerAppendEntries, one per entry in the view\n        proof { Engine::lemma_out_frame_trans(pre.output, mid.output, self.output); }   // [O4-4]\n\n        Ok(last)\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ("    pub(crate) fn handle_append_entries(&mut self, vote: &VoteOf, segment: LogSegment, tx: AppendEntriesTx)\n        requires self.wf(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n    {\n",
         "    pub(crate) fn handle_append_entries(&mut self, vote: &VoteOf, segment: LogSegment, tx: AppendEntriesTx)\n        requires self.inv(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n            self.ae_req_ok(*vote, segment),   // [O4-4, K row 36] a well-formed request (coupling.md §10)\n        ensures self.inv_owed(*vote), crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output),   // [O4-4] the commit step owed (coupling.md §2.9)\n            self.config == old(self).config, self.state.gs.universe == old(self).state.gs.universe, crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, true, self.state.vote.data.leader_id, self.state.vote.data.committed)),   // [O4-4 (d)]\n    {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        let stream_result: StreamAppendResult = self.append_entries(vote, segment).map_err(Into::into);\n',
         '        let ghost pre = *self;   // [O4-4]\n        let stream_result: StreamAppendResult = self.append_entries(vote, segment).map_err(Into::into);\n        let ghost e1 = *self;   // [O4-4]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('            resp: Respond::new(stream_result, tx),\n        });\n    }\n',
         '            resp: Respond::new(stream_result, tx),\n        });\n        proof { Engine::lemma_out_frame_trans(pre.output, e1.output, self.output); Engine::lemma_wire_ok_frame(e1, *self); }   // [O4-4] the reply is no message command\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('(*self.state.membership_state.effective).log_id is None,   // [K2] one node initializes, before any leader, on a fresh store (no accepted io, no membership entry)\n',
         '(*self.state.membership_state.effective).log_id is None,   // [K2] one node initializes, before any leader, on a fresh store (no accepted io, no membership entry)\n            self.state.io_state.cluster_committed.value is None,   // [O4-4 (d), K2] nor a cluster commit\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        # [O4-4 (d)] the new leader's accepted io
        ('        self.state.accept_log_io(IOId::new_log_io(vote, last_log_id));\n',
         "        self.state.accept_log_io(IOId::new_log_io(vote, last_log_id));\n        let ghost st_a = self.state;   // [O4-4 (d)]\n        proof {   // [O4-4 (d)] the leader's io: the committed vote's, at its last log id\n            reveal(RaftState::wf); reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp;\n            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();\n            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, mid.state.vote.data.leader_id, mid.state.vote.data.committed);\n            assert(st_a.lead_io_ok());\n        }\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('mid.lemma_append_coupled(*self, es); }\n',
         "crate::ports::openraft::coupling::leader::lemma_leader_io_append(st_a, self.state, st_a.vote.data.leader_id); mid.lemma_append_coupled(*self, es); }   // [O4-4 (d)] the leader's io after the append\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn startup(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         '    pub(crate) fn startup(&mut self)\n        requires self.wf(), self.state.has_room(),\n            self.config.enable_leader_restore,   // [K7] the gate: leader restore on\n            if self.resumes() { self.inv_resume() } else { self.inv() },   // [O4-6] after `ghost_restart` (or `ghost_init`)\n        ensures self.inv(), crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output),\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            if self.config.enable_leader_restore {\n                VoteHandler::update_internal_server_state(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate);\n                return;\n',
         "            if self.config.enable_leader_restore {\n                let ghost pre = *self;   // [O4-6]\n                VoteHandler::update_internal_server_state(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate);\n                self.ghost_resume(Ghost(pre));   // [O4-6] the restored leader's blank entry and eager sends\n                return;\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        self.state.server_state = server_state;\n',
         '        let ghost pre_ss = *self;   // [O4-6]\n        self.state.server_state = server_state;\n        proof { Engine::lemma_inv_server_state(pre_ss, *self); }   // [O4-6] the server state is no part of the invariant\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn refresh_server_state(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         "    pub(crate) fn refresh_server_state(&mut self)\n        requires self.inv(), self.state.has_room(),\n            // [O4-7, K row 45] static voters: this node is a member (as K row 42); and not `initialize`'s term-0 committed\n            // vote before the first election (coupling.md §7)\n            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),\n            !(self.state.vote.data.committed && self.state.vote.data.leader_id.node_id == self.config.id && self.state.vote.data.leader_id.term == 0),\n        ensures self.inv(),\n    {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        VoteHandler::update_internal_server_state(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate);\n    }\n\n    /// Update Engine state when snapshot building completes or is deferred.',
         '        let ghost pre = *self;   // [O4-7]\n        VoteHandler::update_internal_server_state(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate);\n        proof {   // [O4-7] the same leader, the same candidate, or a follower already: a stutter\n            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);\n            if pre.leader is Some { crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress); }\n            reveal(crate::ports::openraft::raft_state::RaftState::wf);\n            if pre.state.is_leader_spec(pre.config.id) { assert(pre.leader is Some); }   // the same leader (`roles_ok`, K row 45)\n            else if pre.state.is_leading_spec(pre.config.id) { assert(*self == (Engine { output: self.output, ..pre })); }   // the candidate, kept\n            else { assert(self.leader is None); }   // a follower: the roles were dropped already\n            Engine::lemma_inv_frame_misc(pre, *self);\n        }\n    }\n\n    /// Update Engine state when snapshot building completes or is deferred.', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn trigger_transfer_leader(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         '    pub(crate) fn trigger_transfer_leader(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)\n        requires self.inv(), self.state.has_room(),\n        ensures self.inv(),\n    {\n        let ghost pre = *self;   // [O4-7]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        LeaderHandler::transfer_leader(&mut self.config, leader, &mut self.state, &mut self.output, to);\n    }\n',
         '        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n        LeaderHandler::transfer_leader(&mut self.config, leader, &mut self.state, &mut self.output, to);\n        proof {   // [O4-7] the transfer target, the lease and a zero-component broadcast (S1): a stutter\n            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);\n            crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress);\n            reveal(crate::ports::openraft::raft_state::RaftState::wf);\n            Engine::lemma_inv_frame_misc(pre, *self);\n        }\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn try_purge_log(&mut self)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         '    pub(crate) fn try_purge_log(&mut self)\n        requires self.inv(), self.state.has_room(),\n        ensures self.inv(),   // [O4-5] the purge is a view\n    {\n        let ghost pre = *self;   // [O4-5]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            // For follower/learner, no other tasks are using logs, just purge.\n            LogHandler::purge_log(&mut self.config, &mut self.state, &mut self.output);\n        }\n    }\n',
         '            // For follower/learner, no other tasks are using logs, just purge.\n            LogHandler::purge_log(&mut self.config, &mut self.state, &mut self.output);\n        }\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_purge(pre, *self); }   // [O4-5]\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn trigger_purge_log(&mut self, mut index: u64)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         '    pub(crate) fn trigger_purge_log(&mut self, mut index: u64)\n        requires self.inv(), self.state.has_room(),\n        ensures self.inv(),\n    {\n        let ghost pre = *self;   // [O4-5]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        LogHandler::update_purge_upto(&mut self.config, &mut self.state, &mut self.output, log_id);\n        self.try_purge_log();\n    }\n',
         "        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); }\n        LogHandler::update_purge_upto(&mut self.config, &mut self.state, &mut self.output, log_id);\n        proof { Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] the target is this log's id within the snapshot\n        self.try_purge_log();\n    }\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn on_building_snapshot_done(&mut self, meta: Option<SnapshotMetaOf>)\n        requires self.wf(), self.state.has_room(),\n    {\n',
         '    pub(crate) fn on_building_snapshot_done(&mut self, meta: Option<SnapshotMetaOf>)\n        requires self.inv(), self.state.has_room(),\n            // [O4-5, K row 46] a built snapshot holds applied entries: its last log id is a committed id of this log\n            crate::ports::openraft::coupling::purge::built_snap_ok(self.state, meta),\n        ensures self.inv(),\n    {\n        let ghost pre = *self;   // [O4-5]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            crate::ports::openraft::shims::tracing::info!("snapshot building deferred by state machine, no meta update");\n            return;\n',
         '            crate::ports::openraft::shims::tracing::info!("snapshot building deferred by state machine, no meta update");\n            proof { Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] only the io\'s flag\n            return;\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        let updated = SnapshotHandler::update_snapshot(&mut self.state, &mut self.output, meta);\n        if !updated {\n            return;\n        }\n\n        LogHandler::schedule_policy_based_purge(&mut self.config, &mut self.state, &mut self.output);\n        self.try_purge_log();\n    }\n',
         '        let updated = SnapshotHandler::update_snapshot(&mut self.state, &mut self.output, meta);\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] the new snapshot (K row 46)\n        if !updated {\n            return;\n        }\n\n        let ghost mid = *self;   // [O4-5]\n        LogHandler::schedule_policy_based_purge(&mut self.config, &mut self.state, &mut self.output);\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_snap_change(mid, *self); }   // [O4-5] the purge target within the snapshot\n        self.try_purge_log();\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ("        requires self.wf(), self.state.has_room(), Self::snapshot_request_ok(self.state, vote, snapshot), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] not this node's own vote\n    {\n",
         "        requires self.inv(), self.state.has_room(), Self::snapshot_request_ok(self.state, vote, snapshot), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] not this node's own vote\n            self.snap_req_ok(vote, snapshot),   // [O4-5, K row 47] a well-formed request; its content is the sender's log prefix\n        ensures self.inv(), crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output),\n    {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        let vote_res = VoteHandler::accept_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote, tx, |state, _rejected| {\n',
         '        let ghost pre = *self;   // [O4-5]\n        let ghost sn = snapshot;   // [O4-5]\n        proof { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }   // [O4-5]\n        let vote_res = VoteHandler::accept_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote, tx, |state, _rejected| {\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        let Some(tx) = vote_res else {\n            return;\n        };\n\n        let leader_vote = self.following_leader_vote();\n',
         "        let Some(tx) = vote_res else {\n            self.ghost_snap_stale(Ghost(pre), Ghost(vote), Ghost(sn));   // [O4-5, S11] the stale refusal\n            return;\n        };\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n        self.ghost_ae_vote(Ghost(pre), Ghost(vote), Ghost(crate::ports::openraft::coupling::snap::snap_msg(pre.state.universe(), vote, sn)));   // [O4-5] LStepDown when the term rises\n        let ghost mid = *self;   // [O4-5]\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(47, mid.snap_agree_ok(vote, sn)); }   // [O4-5, B row 47] the snapshot lies in one log with this node's ids\n        let leader_vote = self.following_leader_vote();\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        self.output.push_command(Command::Respond {\n            when: cond,\n            resp: Respond::new(res, tx),\n        });\n    }\n',
         '        let ghost installed = cond is Some;   // [O4-5]\n        let ghost e1 = *self;   // [O4-5]\n        self.output.push_command(Command::Respond {\n            when: cond,\n            resp: Respond::new(res, tx),\n        });\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); Engine::lemma_out_frame_trans(mid.output, e1.output, self.output); }\n        self.ghost_snap_install(Ghost(mid), Ghost(vote), Ghost(sn), Ghost(installed));   // [O4-5] LInstallSnapshot\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        self.ghost_become_leader(Ghost(pre));\n',
         '        proof { pre.lemma_noop_of_candidate(self.leader.unwrap().noop_log_id); }   // [O4-7] the blank entry\n        self.ghost_become_leader(Ghost(pre));\n', 'O4 recording (ghost-op calls and their proof blocks)'),
    ],
    ("openraft", "raft_state/log_state_reader.rs"): [
        # [O4-4] the log id at an index (`ref_view`), and what `has_log_id` answers
        ("    fn ref_log_id(&self, index: u64) -> Option<RefLogId<'_, CLID>>;\n",
         "    /// [O4-4] The log id at `index`, as the reader states it, and when the reader is well formed.\n"
         "    spec fn ref_view(&self, index: u64) -> Option<LogId<CLID>>;\n"
         "    spec fn reader_ok(&self) -> bool;\n\n"
         "    fn ref_log_id(&self, index: u64) -> (r: Option<RefLogId<'_, CLID>>)\n"
         "        ensures self.reader_ok() ==> match r { Some(x) => self.ref_view(index) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.ref_view(index) is None };   // [O4-4]\n", L_Q),
        ("    fn has_log_id(&self, log_id: impl RaftLogId<CommittedLeaderId = CLID>) -> bool\n",
         "    fn has_log_id(&self, log_id: impl RaftLogId<CommittedLeaderId = CLID>) -> (r: bool)\n", L_Q),
        ("matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),\n    {\n        if log_id.index() < self.committed().next_index() {\n",
         "matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),\n"
         "        ensures   // [O4-4] below the commit, or the log id at its index\n"
         "            (self.reader_ok() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<CLID>()) ==> r == (log_id.index_spec() < <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.committed_spec()) || self.ref_view(log_id.index_spec()) == Some(crate::ports::openraft::log_id::log_id_of(log_id))),\n"
         "    {\n        if log_id.index() < self.committed().next_index() {\n", L_Q),
        ("    fn get_log_id(&self, index: u64) -> Option<LogId<CLID>> {\n",
         "    fn get_log_id(&self, index: u64) -> (r: Option<LogId<CLID>>)\n        ensures (self.reader_ok() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>()) ==> r == self.ref_view(index),   // [O4-4]\n    {\n", L_Q),
    ],
    ("openraft", "log_id/option_ref_log_id_ext.rs"): [
        # [O4-4] an optional log-id reference, owned
        ("    fn to_log_id(&self) -> Option<LogId<CLID>>;\n",
         "    spec fn owned_spec(&self) -> Option<LogId<CLID>>;   // [O4-4]\n    fn to_log_id(&self) -> (r: Option<LogId<CLID>>)\n        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() ==> r == self.owned_spec();   // [O4-4]\n", L_Q),
        ("    fn to_log_id(&self) -> Option<LogId<CLID>> {\n        self.as_ref().map(|r| LogId::new(r.leader_id.clone(), r.index))\n    }\n",
         "    open spec fn owned_spec(&self) -> Option<LogId<CLID>> { match *self { Some(x) => Some(crate::ports::openraft::log_id::log_id_of(x)), None => None } }   // [O4-4]\n\n    fn to_log_id(&self) -> (r: Option<LogId<CLID>>)\n        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() ==> r == self.owned_spec(),\n    {\n"
         "        match self.as_ref() { Some(r) => Some(LogId::new(r.leader_id.clone(), r.index)), None => None }   // [O4-4, T3] `Option::map` with a closure written as a match\n    }\n", L_Q),
    ],
    ("openraft", "engine/handler/following_handler/mod.rs"): [
        # [O4-4] truncation at the state: the log ids below `since` kept, none at or above it
        ("        ensures state.vote == old(state).vote, state.io_state == old(state).io_state, *config == *old(config), state.wf(),\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        crate::ports::openraft::shims::tracing::debug!(\"truncate logs since index {}\", since);\n",
         "        ensures state.vote == old(state).vote, state.io_state == old(state).io_state, *config == *old(config), state.wf(),\n"
         "            old(state).log_ids.last_index_view() < u64::MAX ==> (state.log_ids.purged == old(state).log_ids.purged\n"
         "                && (forall|j: int| #![trigger state.log_ids.at_view(j)] j < since ==> state.log_ids.at_view(j) == old(state).log_ids.at_view(j))\n"
         "                && (forall|j: int| #![trigger state.log_ids.at_view(j)] j >= since ==> state.log_ids.at_view(j) is None)\n"
         "                && (since as int <= old(state).log_ids.last_index_view() ==> (state.log_ids.last_index_view() == since - 1 || (state.log_ids.key_log_ids.len() == 0 && state.log_ids.purged is None)))\n"
         "                && ((since >= 1 && since as int <= old(state).log_ids.last_index_view()) ==> state.log_ids.last_index_view() == since - 1)\n"
         "                && (old(state).log_ids.at_view(since as int) is None ==> state.log_ids == old(state).log_ids)),   // [O4-4]\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); }   // [O4-4]\n"
         "        crate::ports::openraft::shims::tracing::debug!(\"truncate logs since index {}\", since);\n", L_Q),
        ("            crate::ports::openraft::shims::tracing::debug!(\"skip truncating absent log at index {}\", since);\n            return;\n",
         "            crate::ports::openraft::shims::tracing::debug!(\"skip truncating absent log at index {}\", since);\n"
         "            proof { crate::ports::openraft::coupling::view::lemma_at_view_beyond(state.log_ids); }   // [O4-4] nothing at `since`: it lies past the last\n"
         "            return;\n", L_Q),
        ("        ensures r is Ok ==> (*state == *old(state) && *config == *old(config))\n    {\n",
         "        ensures r is Ok ==> (*state == *old(state) && *config == *old(config)),\n"
         "            r is Err ==> state.wf(),   // [O4-4]\n"
         "            r is Ok ==> match prev_log_id { Some(p) => old(state).reader_ok() ==> (p.index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(state).io_state.apply_progress.accepted) || old(state).log_ids.at_view(p.index as int) == Some(*p)), None => true },   // [O4-4] the prev matches\n"
         "            r is Err ==> match prev_log_id {   // [O4-4] the prev conflicts; the log is cut at it\n"
         "                Some(p) => {\n"
         "                    &&& (old(state).reader_ok() ==> (p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(state).io_state.apply_progress.accepted) && old(state).log_ids.at_view(p.index as int) != Some(*p)))\n"
         "                    &&& state.vote == old(state).vote && state.io_state == old(state).io_state && state.gs == old(state).gs && *config == *old(config)\n"
         "                    &&& old(state).log_ids.last_index_view() < u64::MAX ==> (state.log_ids.purged == old(state).log_ids.purged\n"
         "                        && (forall|j: int| #![trigger state.log_ids.at_view(j)] j < p.index ==> state.log_ids.at_view(j) == old(state).log_ids.at_view(j))\n"
         "                        && (forall|j: int| #![trigger state.log_ids.at_view(j)] j >= p.index ==> state.log_ids.at_view(j) is None)\n"
         "                        && (p.index as int <= old(state).log_ids.last_index_view() ==> (state.log_ids.last_index_view() == p.index - 1 || (state.log_ids.key_log_ids.len() == 0 && state.log_ids.purged is None)))\n"
         "                        && ((p.index >= 1 && p.index as int <= old(state).log_ids.last_index_view()) ==> state.log_ids.last_index_view() == p.index - 1)\n"
         "                        && (old(state).log_ids.at_view(p.index as int) is None ==> state.log_ids == old(state).log_ids))\n"
         "                },\n"
         "                None => false,\n"
         "            },\n"
         "    {\n", L_Q),
        # [O4-4] a membership append leaves the log ids; an append of consecutive entries extends them
        ("        ensures state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let memberships = Self::last_two_memberships(entries);\n",
         "        ensures state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n            state.log_ids == old(state).log_ids,   // [O4-4]\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let memberships = Self::last_two_memberships(entries);\n", L_Q),
        ("        ensures state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        crate::ports::openraft::shims::verus_glue::debug_assert!(!entries.is_empty());\n",
         "        ensures state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),\n"
         "            state.log_ids.purged == old(state).log_ids.purged, state.log_ids.wf(),   // [O4-4]\n"
         "            crate::ports::openraft::coupling::view::consecutive_after(old(state).log_ids, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)) ==> crate::ports::openraft::coupling::view::extended_view(old(state).log_ids, state.log_ids, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)),\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        crate::ports::openraft::shims::verus_glue::debug_assert!(!entries.is_empty());\n", L_Q),
        ("        state.extend_log_ids(ref_log_ids);\n        Self::append_membership(leader_vote, config, state, output, &entries);\n",
         "        proof { assert(ref_log_ids@.map_values(|x: crate::ports::openraft::type_config::alias::RefLogIdOf<'_>| crate::ports::openraft::log_id::log_id_of(x)) =~= entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)) by { assert forall|j: int| 0 <= j < ref_log_ids.len() implies #[trigger] crate::ports::openraft::log_id::log_id_of(ref_log_ids@[j]) == entries@[j].log_id by {} } }   // [O4-4]\n"
         "        state.extend_log_ids(ref_log_ids);\n        Self::append_membership(leader_vote, config, state, output, &entries);\n", L_Q),
        # [O4-4] the accept: the log ids after the conflict point (`first_conflict`)
        ("        ensures state.io_state.log_progress.accepted is Some,\n",
         "        ensures state.io_state.log_progress.accepted is Some,\n"
         "            state.vote == old(state).vote, state.io_state.apply_progress == old(state).io_state.apply_progress,   // [O4-4]\n"
         "            state.log_ids.wf(), crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, IOId::of_vote_spec(state.vote.data)), *config == *old(config), state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4] the log ids' and the io's parts of the state's invariant\n"
         "            state.io_state.log_progress.accepted == crate::ports::openraft::coupling::follow::acc_io_after(old(state).io_state.log_progress.accepted, *leader_vote, prev_log_id, entries@),   // [O4-4] the greater accepted io\n"
         "            (old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX) ==> (state.log_ids.purged == old(state).log_ids.purged\n"
         "                && (crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0) == entries.len() ==> state.log_ids == old(state).log_ids)\n"
         "                && (crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0) < entries.len() ==> crate::ports::openraft::coupling::follow::accepted_ids(old(state).log_ids, state.log_ids, entries@, crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0)))),\n", L_Q),
        ("        let since = state.first_conflicting_index(&entries);\n",
         "        proof { reveal(RaftState::wf); }   // [O4-4] the state's invariant, to the end\n"
         "        let ghost es = entries@;   // [O4-4]\n"
         "        let since = state.first_conflicting_index(&entries);\n"
         "        proof { if old(state).reader_ok() { crate::ports::openraft::coupling::follow::lemma_first_conflict_eq(*old(state), es, since as int, 0); } }   // [O4-4] the state's log ids and commit are as they were\n", L_Q),
        ("            Self::do_append_entries(leader_vote, config, state, output, entries);\n",
         "            let ghost mid = state.log_ids;   // [O4-4]\n"
         "            Self::do_append_entries(leader_vote, config, state, output, entries);\n"
         "            proof {   // [O4-4]\n"
         "                if old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX {\n"
         "                    assert(entries@ =~= es.subrange(since as int, es.len() as int));\n"
         "                    assert(crate::ports::openraft::coupling::view::consecutive_after(mid, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id))) by { reveal(crate::ports::openraft::coupling::view::consecutive_after); }\n"
         "                    crate::ports::openraft::coupling::follow::lemma_accepted_ids(old(state).log_ids, mid, state.log_ids, es, since as int);\n"
         "                }\n"
         "            }\n", L_Q),
        # [O4-4] the accepted io after an accept
        ('        let last_log_id = entries.as_slice().last().map(|ent| ent.log_id());\n        let last_log_id = std::cmp::max(prev_log_id, last_log_id);\n\n        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));\n',
         '        let last_log_id = match entries.as_slice().last() { Some(ent) => Some(ent.log_id()), None => None };   // [O4-4, T3] `Option::map` with a closure written as a match\n        proof { assert(last_log_id == (if entries.len() > 0 { Some(entries@[entries.len() - 1].log_id) } else { None })); }   // [O4-4]\n        let ghost l0 = last_log_id;   // [O4-4]\n        let last_log_id = std::cmp::max(prev_log_id, last_log_id);\n        proof { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); assert(last_log_id == crate::ports::openraft::coupling::follow::acc_last(prev_log_id, entries@)); }   // [O4-4]\n\n        let ghost acc0 = state.io_state.log_progress.accepted;   // [O4-4]\n        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));\n        proof { assert(state.io_state.log_progress.accepted == crate::ports::openraft::coupling::follow::acc_io_after(acc0, *leader_vote, prev_log_id, entries@)); }   // [O4-4] the greater accepted io\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> Option<Condition>\n',
         '    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> (r: Option<Condition>)\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            snapshot.meta.last_membership.log_id == (*state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*state.membership_state.committed).membership,\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n        let meta = &snapshot.meta;\n',
         '            snapshot.meta.last_membership.log_id == (*state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*state.membership_state.committed).membership,\n        ensures\n            *config == *old(config),\n            (r is None || crate::ports::openraft::coupling::purge::install_pre(*old(state), snapshot.meta.last_log_id.unwrap())) ==> state.wf(),   // [O4-5]\n            r is None ==> *state == *old(state),   // [O4-5] declined\n            r is None ==> (snapshot.meta.last_log_id is None || !crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).io_state.apply_progress.accepted) || !crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).snapshot_meta.last_log_id)),   // why\n            r is Some ==> (snapshot.meta.last_log_id is Some   // [O4-5] installed\n                && crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).io_state.apply_progress.accepted)\n                && state.vote == old(state).vote\n                && state.snapshot_meta == snapshot.meta && state.purge_upto == snapshot.meta.last_log_id\n                && state.io_state.apply_progress.accepted == snapshot.meta.last_log_id\n                && state.io_state.cluster_committed == old(state).io_state.cluster_committed\n                && (crate::ports::openraft::coupling::purge::install_pre(*old(state), snapshot.meta.last_log_id.unwrap()) ==> crate::ports::openraft::coupling::purge::install_ids(old(state).log_ids, state.log_ids, snapshot.meta.last_log_id.unwrap()))   // [O4-5] the log ids\n                && state.io_state.log_progress.accepted == (if <Option<crate::ports::openraft::raft_state::IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: *leader_vote, log_id: Some(snapshot.meta.last_log_id.unwrap()) })), &old(state).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: *leader_vote, log_id: Some(snapshot.meta.last_log_id.unwrap()) })) } else { old(state).io_state.log_progress.accepted })),\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::coupling::quorum::lemma_clone_clid(); crate::ports::openraft::shims::verus_glue::lemma_clone_snap_meta(); }\n        let meta = &snapshot.meta;\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn membership_install_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, membership: StoredMembershipOf, snapshot_last_log_index: u64)\n        requires membership.log_id == (*state.membership_state.committed).log_id ==> membership.membership == (*state.membership_state.committed).membership,\n    {\n',
         '    fn membership_install_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, membership: StoredMembershipOf, snapshot_last_log_index: u64)\n        requires membership.log_id == (*state.membership_state.committed).log_id ==> membership.membership == (*state.membership_state.committed).membership,\n        ensures state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.io_state == old(state).io_state, *config == *old(config),   // [O4-5] the membership and the server state only\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('                snap_last_log_id,\n                committed,\n            );\n        }\n\n        // 1. Truncate all logs if conflict.\n',
         "                snap_last_log_id,\n                committed,\n            );\n        }\n\n        let ghost st0 = *state;   // [O4-5]\n        proof {   // [O4-5] the snapshot's id is above the commit, so above the purged id\n            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {\n                reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_log_id_order_total(snap_last_log_id, snap_last_log_id);\n                crate::ports::openraft::coupling::purge::lemma_purged_below_snap(st0, snap_last_log_id);\n            }\n        }\n        // 1. Truncate all logs if conflict.\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        state.purge_upto = Some(snap_last_log_id.clone());\n        LogHandler::purge_log(config, state, output);\n',
         "        state.purge_upto = Some(snap_last_log_id.clone());\n        proof {   // [O4-5] the purge's premises: the state's invariant; the target held, or past the last id\n            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {\n                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);\n                crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);\n                crate::ports::openraft::coupling::view::lemma_at_view_beyond(state.log_ids);\n                assert(state.log_ids.wf());\n                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();\n                assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, crate::ports::openraft::raft_state::IOId::of_vote_spec(state.vote.data)));\n                assert(state.log_below_vote());\n                assert(state.cc_le());\n                assert(state.wf());\n            }\n        }\n        LogHandler::purge_log(config, state, output);\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> (r: Option<Condition>)\n        requires\n            state.wf(),\n',
         "    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> (r: Option<Condition>)\n        requires\n            state.wf(),\n            leader_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,   // [O4-5] the leader's vote is the (committed) vote\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        if snap_last_log_id.as_ref() <= state.local_committed() {\n',
         '        if snap_last_log_id.as_ref() <= state.local_committed() {\n            proof { broadcast use vstd::laws_cmp::group_laws_cmp; if let (Some(a), Some(b)) = (snap_last_log_id, state.io_state.apply_progress.accepted) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, b); } }   // [O4-5]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        LogHandler::purge_log(config, state, output);\n\n        Some(Condition::Snapshot {\n',
         "        LogHandler::purge_log(config, state, output);\n        proof {   // [O4-5] the state's invariant after the purge: the last id stays, or is the snapshot's (at most the vote's leader)\n            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {\n                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);\n                crate::ports::openraft::coupling::view::lemma_at_view_last(st0.log_ids);\n                crate::ports::openraft::coupling::view::lemma_at_view_last(state.log_ids);\n                if st0.log_ids.at_view(snap_last_log_id.index as int) == Some(snap_last_log_id) {\n                    let x0 = st0.log_ids.last_spec().unwrap();\n                    assert(state.log_ids.at_view(x0.index as int) == Some(x0));\n                }\n                assert(state.log_below_vote());\n                assert(state.wf());\n            }\n        }\n\n        Some(Condition::Snapshot {\n", 'O4 recording (ghost-op calls and their proof blocks)'),
    ],
    ("openraft", "engine/command.rs"): [
        # E1: a state-machine command is not a message (the conversion's specification, deferred by O2)
        ("impl vstd::std_specs::convert::FromSpecImpl<sm::Command> for Command\n{\n    open spec fn obeys_from_spec() -> bool { false }\n    open spec fn from_spec(v: sm::Command) -> Self { arbitrary() }\n}\n",
         "impl vstd::std_specs::convert::FromSpecImpl<sm::Command> for Command\n{\n    open spec fn obeys_from_spec() -> bool { true }   // [O4] the conversion is the variant\n    open spec fn from_spec(v: sm::Command) -> Self { Command::StateMachine { command: v } }\n}\n", L_INV),
    ],
    ("openraft", "engine/handler/log_handler/mod.rs"): [
        ('*config == *old(config),\n    {\n        let st = &mut *state;\n        let purge_upto = st.purge_upto();\n',
         '*config == *old(config),\n            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> (state.log_ids == old(state).log_ids || (old(state).purge_upto matches Some(u) && crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, u))),   // [O4-5] a purge to the target, or nothing\n            *state == (RaftState { log_ids: state.log_ids, ..*old(state) }),\n            (old(state).purge_upto matches Some(u) && ((u.index as int) > old(state).log_ids.last_index_view() || old(state).log_ids.last_spec() is None)\n                && (old(state).log_ids.purged matches Some(p) ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&p, &u) == Some(core::cmp::Ordering::Less)))\n                ==> (state.log_ids.purged == old(state).purge_upto && state.log_ids.key_log_ids@.len() == 0),   // [O4-5] the install purge past the last id\n            (old(state).wf() && old(state).has_room() && (old(state).purge_upto matches Some(u) && old(state).log_ids.at_view(u.index as int) == Some(u)\n                && (old(state).log_ids.purged matches Some(p) ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&p, &u) == Some(core::cmp::Ordering::Less))))\n                ==> crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, old(state).purge_upto.unwrap()),   // [O4-5] a held target above the purged id\n    {\n        let st = &mut *state;\n        let purge_upto = st.purge_upto();\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        st.purge_log(&upto);\n        output.push_command(Command::PurgeLog { upto });\n',
         '        let ghost st0 = *st;   // [O4-5]\n        st.purge_log(&upto);\n        proof {   // [O4-5] at or below the purged id nothing moves; above it the target is held (`snap_in`)\n            if st0.wf() && st0.snap_in() && st0.has_room() {\n                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::quorum::lemma_clone_clid();\n                if !(st0.log_ids.purged matches Some(p) && upto.index <= p.index) {\n                    assert(st0.log_ids.at_view(upto.index as int) == Some(upto));\n                    crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);\n                }\n            }\n            if st0.wf() && st0.has_room() && st0.log_ids.at_view(upto.index as int) == Some(upto) {   // a held target above the purged id\n                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::quorum::lemma_clone_clid();\n                crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);\n                if let Some(p) = st0.log_ids.purged { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, upto); if upto.index == p.index { assert(st0.log_ids.at_view(p.index as int) == Some(p)); } }\n            }\n        }\n        output.push_command(Command::PurgeLog { upto });\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        if purge_upto <= st.last_purged_log_id() {\n            return;\n        }\n',
         '        if purge_upto <= st.last_purged_log_id() {\n            proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); if let (Some(u), Some(p)) = (st.purge_upto, st.log_ids.purged) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, u); } }   // [O4-5]\n            return;\n        }\n        proof { assert(purge_upto == match st.purge_upto { Some(x) => Some(&x), None => None }); }   // [O4-5]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('state.purge_upto == Some(purge_upto), *config == *old(config), old(state).wf() ==> state.wf()\n    {\n',
         'state.purge_upto == Some(purge_upto), *config == *old(config), old(state).wf() ==> state.wf(),\n            *state == (RaftState { purge_upto: Some(purge_upto), ..*old(state) }),   // [O4-5]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn calc_purge_upto(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput) -> Option<LogIdOf>\n        ensures *state == *old(state), *config == *old(config),\n',
         '    pub(crate) fn calc_purge_upto(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput) -> (r: Option<LogIdOf>)\n        ensures *state == *old(state), *config == *old(config),\n            (state.log_ids.wf() && state.log_ids.last_index_view() < u64::MAX) ==> (r matches Some(x) ==> state.log_ids.at_view(x.index as int) == Some(x)\n                && (x.index == 0 || (state.snapshot_meta.last_log_id matches Some(sn) && x.index <= sn.index))),   // [O4-5] a held id within the snapshot\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        log_id.to_log_id()\n    }\n}\n',
         '        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }   // [O4-5]\n        log_id.to_log_id()\n    }\n}\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('*config == *old(config), old(state).wf() ==> state.wf()\n    {\n        proof { reveal(RaftState::wf); }\n        if let Some(purge_upto) = Self::calc_purge_upto(config, state, output) {\n',
         '*config == *old(config), old(state).wf() ==> state.wf(),\n            *state == (RaftState { purge_upto: state.purge_upto, ..*old(state) }),\n            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> state.snap_in(),   // [O4-5] the target lies within the snapshot\n    {\n        proof { reveal(RaftState::wf); }\n        if let Some(purge_upto) = Self::calc_purge_upto(config, state, output) {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "engine/handler/snapshot_handler/mod.rs"): [
        ('!r ==> *state == *old(state), old(state).wf() ==> state.wf()\n    {\n',
         '!r ==> *state == *old(state), old(state).wf() ==> state.wf(),\n            *state == (RaftState { snapshot_meta: state.snapshot_meta, ..*old(state) }),   // [O4-5]\n            !r ==> !crate::ports::openraft::coupling::quorum::p_gt(meta.last_log_id, old(state).snapshot_meta.last_log_id),   // [O4-5] not above the current snapshot\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        if meta.last_log_id.as_ref() <= state.snapshot_last_log_id() {\n',
         '        if meta.last_log_id.as_ref() <= state.snapshot_last_log_id() {\n            proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); if let (Some(a), Some(b)) = (meta.last_log_id, state.snapshot_meta.last_log_id) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, b); } }   // [O4-5]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
    ],
    ("openraft", "engine/handler/vote_handler/mod.rs"): [
        ("(*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && ",
         "(*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted }) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && ", L_INV),
        ("l.committed_vote.leader_id == old(state).vote.data.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state),",
         "l.committed_vote.leader_id == old(state).vote.data.leader_id)) ==> ((*leader) is Some && state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress == old(state).io_state.log_progress && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),", L_INV),
        ("(*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> (state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state)",
         "(*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> (state.log_ids == old(state).log_ids && state.membership_state == old(state).membership_state && state.io_state.apply_progress == old(state).io_state.apply_progress && state.io_state.cluster_committed == old(state).io_state.cluster_committed && state.io_state.log_progress == old(state).io_state.log_progress && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate))", L_INV),
        # the following state has no candidate either (the vote request's grant reads the role off them)
        ("(*leader) is None, *config == *old(config), state.wf(), state.io_state == old(state).io_state,",
         "(*leader) is None, (*candidate) is None, (*pre_candidate) is None, *config == *old(config), state.wf(), state.io_state == old(state).io_state,", L_INV),
        ("crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> (*leader) is None, *config == *old(config), state.is_leader_spec(config.id) ==> (*leader) is Some,",
         "crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config), state.is_leader_spec(config.id) ==> (*leader) is Some,", L_INV),
        ("r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> (*leader) is None, *config == *old(config),",
         "r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config),", L_INV),
        ("    pub(crate) fn update_internal_server_state(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)\n        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),\n        ensures\n", "    pub(crate) fn update_internal_server_state(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)\n        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),\n        ensures\n            (old(state).is_leader_spec(config.id) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress),   // [O4-3] the same leader keeps its progress\n", L_Q),
        ("    pub(crate) fn become_leader(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)\n        requires state.wf(), state.has_room(), state.vote.data.committed, crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),\n        ensures ", "    pub(crate) fn become_leader(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState)\n        requires state.wf(), state.has_room(), state.vote.data.committed, crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),\n        ensures (*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress),   // [O4-3] the same leader keeps its progress\n            ", L_Q),
        ("    pub(crate) fn update_vote(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState, vote: &VoteOf) -> (r: Result<(), RejectVote>)\n        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),   // [K row] the log index does not saturate\n        ensures\n", "    pub(crate) fn update_vote(config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState, pre_candidate: &mut CandidateState, vote: &VoteOf) -> (r: Result<(), RejectVote>)\n        requires state.wf(), state.has_room(), crate::ports::openraft::engine::Engine::leader_shape(*leader, *state),   // [K row] the log index does not saturate\n        ensures\n            (r is Ok && vote.committed && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) == config.id && (old(state).membership_state.contains_spec(config.id) || (*old(state).membership_state.committed).membership.is_voter_spec(config.id)) && (*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress),   // [O4-3] the same leader keeps its progress\n", L_Q),
        # [O4-4] a greater vote resets the accepted io
        ('(*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress),   // [O4-3] the same leader keeps its progress\n',
         '(*old(leader) matches Some(l) && l.committed_vote.leader_id == vote.leader_id)) ==> ((*leader) matches Some(nl) && nl.progress == (*old(leader)).unwrap().progress),   // [O4-3] the same leader keeps its progress\n            (r is Ok && (crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id || !vote.committed)) ==> state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted }),   // [O4-4] a greater vote resets the accepted io\n            (r is Ok && (crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id || !vote.committed)) ==> state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            state.accept_log_io(IOId::new(vote));\n',
         "            proof { if let Some(acc) = state.io_state.log_progress.accepted { assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, IOId::of_vote_spec(old(state).vote.data))) by { reveal(RaftState::wf); } crate::ports::openraft::shims::verus_glue::lemma_ref_vote_gt_trans(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed, acc.io_vote_parts().0, acc.io_vote_parts().1); } }   // [O4-4] the new vote's io is the greater\n            state.accept_log_io(IOId::new(vote));\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            !state.vote.data.committed ==> state.log_ids == old(state).log_ids,\n',
         '            !state.vote.data.committed ==> state.log_ids == old(state).log_ids,\n            !state.vote.data.committed ==> state.io_state == old(state).io_state,   // [O4-4] an uncommitted vote makes no leader\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('*candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),\n    {\n        proof { reveal(RaftState::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp;',
         "*candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),\n            !(*old(leader) matches Some(l) && l.committed_vote.leader_id == old(state).vote.data.leader_id) ==> (crate::ports::openraft::coupling::restart::fresh_lead(*old(state), *state, *leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),   // [O4-6] a new leader (startup's restore)\n    {\n        proof { reveal(RaftState::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp;", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('.membership_state && state.io_state == old(state).io_state),\n    {\n        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n        if state.is_leader(&config.id) {\n',
         ".membership_state && state.io_state == old(state).io_state),\n            (old(state).is_leader_spec(config.id) && (*old(leader)) is None) ==> (crate::ports::openraft::coupling::restart::fresh_lead(*old(state), *state, *leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate) && crate::ports::openraft::engine::Engine::leader_wf(*leader, *state)),   // [O4-6] startup's restore\n            ((*candidate) is None || *candidate == *old(candidate)) && ((*pre_candidate) is None || *pre_candidate == *old(pre_candidate)),   // [O4-7] a role is dropped or kept\n            (!old(state).is_leader_spec(config.id) && !old(state).is_leading_spec(config.id)) ==> ((*leader) is None && (*candidate) is None && (*pre_candidate) is None && state.log_ids == old(state).log_ids && state.io_state == old(state).io_state),   // [O4-7] the following path drops every role\n    {\n        proof { reveal(crate::ports::openraft::engine::Engine::leader_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }\n        if state.is_leader(&config.id) {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        let new_leader = state.new_leader();\n',
         '        let new_leader = state.new_leader();\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(30, crate::ports::openraft::coupling::view::qs_static(new_leader.progress.quorum_set, state.universe())); }   // [O4-6, boundary row 30] static voters (as at `new_candidate`)\n        let ghost p0 = new_leader.progress;   // [O4-6]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));\n',
         '        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));\n        let ghost st_a = *state;   // [O4-6]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        ReplicationHandler::rebuild_replication_streams(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output, true);\n\n        // If the leader has not yet proposed any log',
         '        ReplicationHandler::rebuild_replication_streams(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output, true);\n        let ghost p1 = (*leader).unwrap().progress;   // [O4-6]\n\n        // If the leader has not yet proposed any log', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('            ReplicationHandler::initiate_replication(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output);\n        }\n    }\n',
         '            ReplicationHandler::initiate_replication(config, (match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }), state, output);\n        }\n        proof {   // [O4-6] the new leader stays fresh; its io names its last log id\n            crate::ports::openraft::coupling::restart::lemma_fresh_kept(p0, p1);\n            crate::ports::openraft::coupling::restart::lemma_fresh_kept(p1, (*leader).unwrap().progress);\n            if st_a.lead_io_ok() && st_a.log_ids.last_spec() is Some && state.log_ids != st_a.log_ids {\n                crate::ports::openraft::coupling::leader::lemma_leader_io_append(st_a, *state, st_a.vote.data.leader_id);\n            }\n        }\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('   // [O3 contract]\n    {\n        let vote_res = Self::update_vote(config, state, output, leader, candidate, pre_candidate, vote);\n',
         "   // [O3 contract]\n            (r is Some) == crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed)),   // [O4-5] `update_vote`'s outcome\n            r is None ==> (*state == *old(state) && *leader == *old(leader) && *candidate == *old(candidate) && *pre_candidate == *old(pre_candidate)),\n            (r is Some && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id) ==> ((*candidate) is None && (*pre_candidate) is None\n                && state.io_state.cluster_committed == old(state).io_state.cluster_committed\n                && state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, old(state).vote.data.leader_id, old(state).vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(*vote)) } else { old(state).io_state.log_progress.accepted })),\n    {\n        let vote_res = Self::update_vote(config, state, output, leader, candidate, pre_candidate, vote);\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        } else {\n            ReplicationHandler::initiate_replication(config, (match leader.as_mut()',
         '        } else {\n            proof { if let Some(x) = last_log_id { if noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) { crate::ports::openraft::coupling::read::lemma_noop_past(x, noop_log_id); } } }   // [O4-7] no blank appended: the blank entry is held\n            ReplicationHandler::initiate_replication(config, (match leader.as_mut()', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('nl.progress == (*old(leader)).unwrap().progress)',
         'nl.progress == (*old(leader)).unwrap().progress && nl.noop_log_id == (*old(leader)).unwrap().noop_log_id)', 'O4 contract (the coupling invariant at an entry point: requires/ensures)', 3),
    ],
    ("openraft", "raft/message/vote.rs"): [
        ("    pub fn new(vote: &VoteOf, last_log_id: Option<LogIdOf>, granted: bool) -> Self {\n",
         "    pub fn new(vote: &VoteOf, last_log_id: Option<LogIdOf>, granted: bool) -> (r: Self)\n        ensures r.vote == *vote, r.vote_granted == granted, r.last_log_id == last_log_id,\n    {\n", L_INV),
    ],
    # [O4-Q] the quorum test, in specifications, and its monotonicity (a superset of a quorum is a quorum)
    ("quorum-set", "quorum/quorum_set.rs"): [
        ("    fn is_quorum<'a, I>(&self, ids: I) -> bool\n    where\n        Self::Id: 'a,\n        I: Iterator<Item = &'a Self::Id> + Clone;\n",
         "    /// [O4-Q] Whether the ids form a quorum, in specifications.\n    spec fn is_quorum_spec(&self, ids: Set<Self::Id>) -> bool;\n\n"
         "    /// [O4-Q] A superset of a quorum is a quorum.\n    proof fn lemma_quorum_monotone(&self, a: Set<Self::Id>, b: Set<Self::Id>)\n        requires self.is_quorum_spec(a), a.subset_of(b),\n        ensures self.is_quorum_spec(b);\n\n"
         "    fn is_quorum<'a, I>(&self, ids: I) -> (r: bool)\n    where\n        Self::Id: 'a,\n        I: Iterator<Item = &'a Self::Id> + Clone,\n"
         "        ensures r == self.is_quorum_spec(vstd::std_specs::iter::IteratorSpec::remaining(&ids).unref().to_set()),\n    ;\n", "O4-Q quorum specification (spec fn / proof fn / requires / ensures: a pure addition)"),
        ("    type Id = T::Id;\n\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n",
         "    type Id = T::Id;\n\n    open spec fn is_quorum_spec(&self, ids: Set<Self::Id>) -> bool { (**self).is_quorum_spec(ids) }   // [O4-Q]\n\n"
         "    proof fn lemma_quorum_monotone(&self, a: Set<Self::Id>, b: Set<Self::Id>) { (**self).lemma_quorum_monotone(a, b); }   // [O4-Q]\n\n"
         "    fn is_quorum<'a, I>(&self, ids: I) -> bool\n", "O4-Q quorum specification (spec fn / proof fn / requires / ensures: a pure addition)"),
        ("        self.as_ref().is_quorum(ids)\n",
         "        (**self).is_quorum(ids)   // [O4, T3] `Arc::as_ref` has no specification in Verus; the deref is the same reference\n",
         "T3 (equivalent rewrite for the O4 proofs: `Arc::as_ref` as the deref)"),
    ],
    ("quorum-set", "quorum/quorum_set_impl.rs"): [
        ("    type Id = ID;\n    #[verifier::exec_allows_no_decreases_clause]\n    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n",
         "    type Id = ID;\n\n"
         "    /// [O4-Q] A majority: more than half of this set's ids are among `ids`.\n"
         "    open spec fn is_quorum_spec(&self, ids: Set<ID>) -> bool { 2 * ids.intersect(self@).len() > self@.len() }\n\n"
         "    proof fn lemma_quorum_monotone(&self, a: Set<ID>, b: Set<ID>) {\n"
         "        vstd::set_lib::lemma_len_intersect::<ID>(self@, b);\n"
         "        assert(a.intersect(self@).subset_of(b.intersect(self@)));\n"
         "        vstd::set_lib::lemma_len_subset(a.intersect(self@), b.intersect(self@));\n"
         "    }\n\n"
         "    #[verifier::external_body]   // [O4-Q, trusted] counts over a cloned generic iterator\n"
         "    #[verifier::exec_allows_no_decreases_clause]\n    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n", "O4-Q trusted residue (external_body: the counting over a cloned generic iterator, which Verus cannot specify)"),
        ("    type Id = ID;\n    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n",
         "    type Id = ID;\n\n"
         "    /// [O4-Q] A joint quorum: a majority of every config.\n"
         "    open spec fn is_quorum_spec(&self, ids: Set<ID>) -> bool { forall|i: int| 0 <= i < self.len() ==> (#[trigger] self[i]).is_quorum_spec(ids) }\n\n"
         "    proof fn lemma_quorum_monotone(&self, a: Set<ID>, b: Set<ID>) {\n"
         "        assert forall|i: int| 0 <= i < self.len() implies (#[trigger] self[i]).is_quorum_spec(b) by { self[i].lemma_quorum_monotone(a, b); }\n"
         "    }\n\n"
         "    #[verifier::external_body]   // [O4-Q, trusted] asks every config over a cloned generic iterator\n"
         "    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n", "O4-Q trusted residue (external_body: the counting over a cloned generic iterator, which Verus cannot specify)"),
    ],
    ("openraft", "membership/membership_impl_quorum_set.rs"): [
        ("    type Id = NID;\n    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n",
         "    type Id = NID;\n\n"
         "    /// [O4-Q] A joint quorum over the membership's configs.\n"
         "    open spec fn is_quorum_spec(&self, ids: Set<NID>) -> bool { forall|i: int| 0 <= i < self.configs.len() ==> (#[trigger] self.configs[i]).is_quorum_spec(ids) }\n\n"
         "    proof fn lemma_quorum_monotone(&self, a: Set<NID>, b: Set<NID>) {\n"
         "        assert forall|i: int| 0 <= i < self.configs.len() implies (#[trigger] self.configs[i]).is_quorum_spec(b) by { self.configs[i].lemma_quorum_monotone(a, b); }\n"
         "    }\n\n"
         "    #[verifier::external_body]   // [O4-Q, trusted] asks every config over a cloned generic iterator\n"
         "    #[verifier::loop_isolation(false)]\n    fn is_quorum<'a, I>(&self, ids: I) -> bool\n", "O4-Q trusted residue (external_body: the counting over a cloned generic iterator, which Verus cannot specify)"),
    ],
    ("openraft", "membership/stored_membership.rs"): [
        ("    type Id = NID;\n    fn is_quorum<'a, I: Iterator<Item = &'a NID> + Clone>(&self, ids: I) -> bool {\n",
         "    type Id = NID;\n\n"
         "    open spec fn is_quorum_spec(&self, ids: Set<NID>) -> bool { self.membership.is_quorum_spec(ids) }   // [O4-Q]\n\n"
         "    proof fn lemma_quorum_monotone(&self, a: Set<NID>, b: Set<NID>) { self.membership.lemma_quorum_monotone(a, b); }   // [O4-Q]\n\n"
         "    fn is_quorum<'a, I: Iterator<Item = &'a NID> + Clone>(&self, ids: I) -> bool {\n", "O4-Q quorum specification (spec fn / proof fn / requires / ensures: a pure addition)"),
    ],
    ("openraft", "proposer/candidate.rs"): [
        ("        ensures r.vote == vote, r.last_log_id == last_log_id, r.wf(),\n    {\n        Self {\n",
         "        ensures r.vote == vote, r.last_log_id == last_log_id, r.wf(),\n"
         "            r.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] a new tally is empty\n"
         "    {\n        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_bool(); }   // [O4-Q]\n"
         "        Self {\n", L_Q),
        ("    pub(crate) open spec fn wf(&self) -> bool {\n        self.progress.wf()\n    }\n",
         "    pub(crate) open spec fn wf(&self) -> bool {\n        self.progress.wf()\n            && self.progress.inv()   // [O4-Q] and the tally's quorum invariant\n    }\n", L_Q),
        ("        requires self.wf(),\n        ensures self.vote == old(self).vote, self.last_log_id == old(self).last_log_id, self.wf(),\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_bool(); crate::ports::openraft::shims::verus_glue::lemma_bool_order(); crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64(); }\n",
         "        requires self.wf(),\n        ensures self.vote == old(self).vote, self.last_log_id == old(self).last_log_id, self.wf(),\n"
         "            // [O4-Q] the granted voters gain at most `target`; a granted quorum is the tally's value\n"
         "            self.progress.quorum_set == old(self).progress.quorum_set,\n"
         "            self.progress.at_least(true).subset_of(old(self).progress.at_least(true).insert(*target)),\n"
         "            r ==> self.progress.quorum_accepted == true,\n"
         "    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_bool(); crate::ports::openraft::shims::verus_glue::lemma_bool_order(); crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64(); crate::ports::openraft::coupling::quorum::lemma_vp_facts_bool(); }\n", L_Q),
        ("    pub(crate) fn grant_by(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool\n",
         "    pub(crate) fn grant_by(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)\n", L_Q),
        ("            return false;\n        };\n        let granted = *granted;\n",
         "            return false;\n        };\n        let granted = *granted;\n", L_Q),
        ("        Self {\n            starting_time,\n            vote,\n            last_log_id,\n            progress: (VecProgress::new(quorum_set.clone(), Vec::new(), IdVal::new_default)),\n",
         "        let progress = VecProgress::new(quorum_set.clone(), Vec::new(), IdVal::new_default);   // [O4-Q, T3] the tally named for its proof\n"
         "        proof { broadcast use vstd::laws_cmp::group_laws_cmp; assert(vstd::laws_cmp::obeys_cmp::<u64>()); crate::ports::openraft::coupling::quorum::lemma_fresh_tally_empty(progress); }   // [O4-Q]\n"
         "        Self {\n            starting_time,\n            vote,\n            last_log_id,\n            progress,   // [O4-Q, T3]\n", "T3 (the tally named for its proof)"),
        ("            r.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] a new tally is empty\n",
         "            r.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] a new tally is empty\n            r.quorum_set == quorum_set, crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]\n", L_Q),
        ("            self.progress.quorum_set == old(self).progress.quorum_set,\n",
         "            self.progress.quorum_set == old(self).progress.quorum_set,\n            self.quorum_set == old(self).quorum_set,   // [O4-3]\n", L_Q),
        ("        ensures r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.leader_id, r.last_log_id == self.last_log_id,\n",
         "        ensures r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.leader_id, r.last_log_id == self.last_log_id,\n            crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == self.quorum_set,   // [O4-3]\n            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,\n", L_Q),
        ('            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,\n    {\n        // Mark the vote',
         "            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,\n            // [O4-7] the blank entry: the last log id when it is the vote's, else past it\n            r.noop_log_id.leader_id == self.vote.leader_id,\n            match self.last_log_id { None => r.noop_log_id.index == 0, Some(x) => if x.leader_id == self.vote.leader_id { r.noop_log_id == x } else { r.noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) } },\n    {\n        // Mark the vote", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    # [O4-Q] a fresh entry: its value is what `Default::default()` returns
    ("quorum-set", "progress/id_val.rs"): [
        ("    pub fn new(id: ID, val: Val) -> Self {\n",
         "    pub fn new(id: ID, val: Val) -> (r: Self)\n        ensures r.id == id, r.val == val,   // [O4-Q]\n    {\n", L_Q),
        ("    pub fn new_default(id: ID) -> Self {\n",
         "    pub fn new_default(id: ID) -> (r: Self)\n        ensures r.id == id, call_ensures(<Val as Default>::default, (), r.val),   // [O4-Q]\n    {\n", L_Q),
    ],
    # [O4-Q] VecProgress: move_up states the rotation it performs and what it passed
    ("quorum-set", "progress/vec_progress.rs"): [
        ("        let mut new_prog = Self::new_from(quorum_set, learner_ids, &mut old, default_entry);\n\n        new_prog.stat = self.stat;\n        new_prog\n",
         "        let mut new_prog = Self::new_from(quorum_set, learner_ids, &mut old, default_entry);\n        let ghost r0 = new_prog;   // [O4-3]\n\n        new_prog.stat = self.stat;\n"
         "        proof { if r0.inv() { crate::ports::openraft::coupling::quorum::lemma_inv_frame(r0, new_prog, -1, r0.quorum_accepted); } }   // [O4-3] the statistics are not in the invariant\n        new_prog\n", L_Q),
        ("        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n    {\n        let mut old = BTreeMap::<Entry::Id, Entry>::new();\n",
         "        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-3] as `new_from`'s\n    {\n        let mut old = BTreeMap::<Entry::Id, Entry>::new();\n", L_Q),
        ('        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n    {\n        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();\n',
         '        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-Q]\n    {\n        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();\n', L_Q),
        ('        ensures\n            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,\n            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(),\n    {\n        // [O2, T3] `update_progress_with(id, |x| *x = value)` written out\n        self.count_update();\n        let index = self.index(id)?;\n        let prev_progress = self.entries[index].progress().clone();\n        self.entries[index].set_progress(value);\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);\n',
         '        ensures\n            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,\n            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(),\n            // [O4-Q] the value returned is the quorum-accepted one; the voters at least any value gain at most `id`;\n            // the invariant is kept\n            r is Some ==> *r.unwrap() == self.quorum_accepted,\n            self.quorum_set == old(self).quorum_set,\n            old(self).wf() ==> forall|q: Entry::Progress| (#[trigger] self.at_least(q)).subset_of(old(self).at_least(q).insert(*id)),\n            (old(self).inv() && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>()) ==> self.inv(),\n    {\n        // [O2, T3] `update_progress_with(id, |x| *x = value)` written out\n        let ghost p_old = *self;   // [O4-Q]\n        self.count_update();\n        let ghost p0 = *self;   // [O4-Q]\n        proof { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(p0, p_old); if p_old.inv() { crate::ports::openraft::coupling::quorum::lemma_inv_frame(p_old, p0, -1, p_old.quorum_accepted); } }\n        let index = self.index(id)?;\n        let prev_progress = self.entries[index].progress().clone();\n        self.entries[index].set_progress(value);\n        proof { if p0.wf() { crate::ports::openraft::coupling::quorum::lemma_set_progress(p0, *self, index as int); } }   // [O4-Q]\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);\n', L_Q),
        ('    #[verifier::loop_isolation(false)]\n    fn new_from(\n        quorum_set: QS,\n        learner_ids: Vec<Entry::Id>,\n        old: &mut BTreeMap<Entry::Id, Entry>,\n        mut default_entry: impl FnMut(Entry::Id) -> Entry,\n    ) -> (r: Self)\n        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n    {\n        let voter_ids = quorum_set.ids();\n        let mut learner_id_set = BTreeSet::<Entry::Id>::new();\n        for id in learner_ids.into_iter() {\n            if !voter_ids.contains(&id) {\n                learner_id_set.insert(id);\n            }\n        }\n        let learner_ids = learner_id_set;\n\n        let mut entries = Vec::<Entry>::new();\n        let voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&voter_ids);\n        for id in voter_ids_snap.iter()\n            invariant forall|id: Entry::Id| default_entry.requires((id,)),\n        {\n            entries.push(match old.remove(id) {\n                Some(entry) => entry,\n                None => default_entry(id.clone()),\n            });\n        }\n\n        let voter_count = entries.len();\n\n        // Initial progress is not necessarily `Progress::default()`: sort voters\n        // in descending progress order and find the greatest accepted value.\n        crate::ports::openraft::shims::verus_glue::sort_by(&mut entries, |a, b| b.progress().cmp(a.progress()));\n\n        let mut quorum_accepted = Entry::Progress::default();\n        for i in 0..voter_count {\n            let mut ids: Vec<Entry::Id> = Vec::new();\n            for j in 0..i + 1 {\n                ids.push(entries[j].id().clone());\n            }\n            if quorum_set.is_quorum(ids.iter()) {\n                quorum_accepted = entries[i].progress().clone();\n                break;\n            }\n        }\n\n        let learner_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&learner_ids);\n        for id in learner_ids_snap.iter()\n            invariant\n                entries.len() >= voter_count,\n                forall|id: Entry::Id| default_entry.requires((id,)),\n        {\n            entries.push(match old.remove(id) {\n                Some(entry) => entry,\n                None => default_entry(id.clone()),\n            });\n        }\n\n        Self {\n            quorum_set,\n            quorum_accepted,\n            voter_count,\n            entries,\n            stat: Default::default(),\n        }\n    }\n',
         '    #[verifier::loop_isolation(false)]\n    fn new_from(\n        quorum_set: QS,\n        learner_ids: Vec<Entry::Id>,\n        old: &mut BTreeMap<Entry::Id, Entry>,\n        mut default_entry: impl FnMut(Entry::Id) -> Entry,\n    ) -> (r: Self)\n        requires forall|id: Entry::Id| default_entry.requires((id,)),\n        ensures r.wf(),\n            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)\n    {\n        let ghost cond = crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>();   // [O4-Q]\n        let voter_ids = quorum_set.ids();\n        let mut learner_id_set = BTreeSet::<Entry::Id>::new();\n        for id in learner_ids.into_iter() {\n            if !voter_ids.contains(&id) {\n                learner_id_set.insert(id);\n            }\n        }\n        let learner_ids = learner_id_set;\n\n        let mut entries = Vec::<Entry>::new();\n        let voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&voter_ids);\n        for id in voter_ids_snap.iter()\n            invariant forall|id: Entry::Id| default_entry.requires((id,)),\n        {\n            entries.push(match old.remove(id) {\n                Some(entry) => entry,\n                None => default_entry(id.clone()),\n            });\n        }\n\n        let voter_count = entries.len();\n\n        // Initial progress is not necessarily `Progress::default()`: sort voters\n        // in descending progress order and find the greatest accepted value.\n        crate::ports::openraft::shims::verus_glue::sort_progress_desc(&mut entries);   // [O4-Q, T6] the sort with its closure, in the glue\n        let ghost sorted = entries@;   // [O4-Q]\n        proof { if cond { assert forall|i: int, j: int| #![trigger sorted[i], sorted[j]] 0 <= i < j < voter_count implies crate::ports::openraft::coupling::quorum::p_ge(sorted[i].progress_spec(), sorted[j].progress_spec()) by {\n            crate::ports::openraft::coupling::quorum::lemma_order(sorted[j].progress_spec(), sorted[i].progress_spec(), sorted[i].progress_spec());\n        } } }\n\n        let mut quorum_accepted = Entry::Progress::default();\n        let ghost d0 = quorum_accepted;   // [O4-Q]\n        let ghost mut hit: int = -1;\n        for i in 0..voter_count\n            invariant   // [O4-Q]\n                entries@ == sorted, voter_count == sorted.len(),\n                hit == -1 ==> quorum_accepted == d0,\n                cond && hit != -1 ==> 0 <= hit < voter_count && quorum_accepted == sorted[hit].progress_spec() && quorum_set.is_quorum_spec(Set::<int>::range(0, hit + 1).map(|t: int| sorted[t].id_spec())),\n        {\n            let mut ids: Vec<Entry::Id> = Vec::new();\n            for j in 0..i + 1\n                invariant cond ==> ids@.len() == j && forall|t: int| 0 <= t < j ==> #[trigger] ids@[t] == sorted[t].id_spec(),   // [O4-Q]\n            {\n                ids.push(entries[j].id().clone());\n            }\n            if quorum_set.is_quorum(ids.iter()) {\n                quorum_accepted = entries[i].progress().clone();\n                proof { if cond { crate::ports::openraft::coupling::quorum::lemma_ids_prefix_seq(sorted, ids@, i as int); } hit = i as int; }   // [O4-Q]\n                break;\n            }\n        }\n\n        let learner_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&learner_ids);\n        for id in learner_ids_snap.iter()\n            invariant\n                entries.len() >= voter_count,\n                forall|id: Entry::Id| default_entry.requires((id,)),\n                entries@.subrange(0, voter_count as int) == sorted, voter_count == sorted.len(),   // [O4-Q]\n        {\n            entries.push(match old.remove(id) {\n                Some(entry) => entry,\n                None => default_entry(id.clone()),\n            });\n        }\n\n        let r = Self {   // [O4-Q, T3] the result named for its proof\n            quorum_set,\n            quorum_accepted,\n            voter_count,\n            entries,\n            stat: Default::default(),\n        };\n        proof { if cond {   // [O4-Q]\n            assert forall|t: int| 0 <= t < voter_count implies #[trigger] r.entries[t] == sorted[t] by { assert(r.entries@.subrange(0, voter_count as int)[t] == r.entries@[t]); }\n            if hit != -1 { assert(r.prefix_ids(hit + 1) =~= Set::<int>::range(0, hit + 1).map(|t: int| sorted[t].id_spec())); }\n            crate::ports::openraft::coupling::quorum::lemma_sorted_inv(r, hit);\n        } }\n        r   // [O4-Q, T3]\n    }\n', L_Q),
        ("    #[verifier::loop_isolation(false)]\n    pub fn update_at(&mut self, index: usize, prev_progress: Entry::Progress) -> &Entry::Progress\n        requires\n            index < old(self).entries.len(),\n            // [O3] the entry's progress did not go backwards from `prev_progress`\n            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),\n            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n        ensures self.entries.len() == old(self).entries.len(), self.voter_count == old(self).voter_count,\n    {\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() >= &prev_progress,);\n\n        // No change, return early\n        if &prev_progress == self.entries[index].progress() {\n            self.debug_assert_progress_valid();\n            return &self.quorum_accepted;\n        }\n\n        // Learner does not grant a value.\n        // And it won't be moved up to adjust the order.\n        if index >= self.voter_count {\n            self.debug_assert_progress_valid();\n            return &self.quorum_accepted;\n        }\n\n        let prev_le_qa = prev_progress <= self.quorum_accepted;\n        let new_gt_qa = self.entries[index].progress() > &self.quorum_accepted;\n\n        // Sort and find the greatest value accepted by a quorum set.\n\n        if new_gt_qa {\n            let new_index = self.move_up(index);\n\n            if prev_le_qa {\n                // From high to low, find the max value that has constituted a quorum.\n                // [O2, T3] the bound `min(voter_count, entries.len())` equals `voter_count` (the voters are\n                // a prefix of the entries, kept by construction); it lets the index be proved locally\n                let voter_end = if self.voter_count < self.entries.len() { self.voter_count } else { self.entries.len() };\n                for i in new_index..voter_end\n                    invariant\n                        self.entries.len() == old(self).entries.len(),\n                        self.voter_count == old(self).voter_count,\n                {\n                    let prog = self.entries[i].progress();\n\n                    // No need to recalculate an already quorum-accepted value.\n                    if prog <= &self.quorum_accepted {\n                        break;\n                    }\n\n                    // Ids of the target that has value GE `entries[i]`\n                    let mut it: Vec<Entry::Id> = Vec::new();\n                    for j in 0..i + 1 {\n                        it.push(self.entries[j].id().clone());\n                    }\n\n                    self.stat.is_quorum_count = self.stat.is_quorum_count.wrapping_add(1);\n\n                    if self.quorum_set.is_quorum(it.iter()) {\n                        self.quorum_accepted = prog.clone();\n                        break;\n                    }\n                }\n            }\n        }\n\n        self.debug_assert_progress_valid();\n        &self.quorum_accepted\n    }\n",
         "    #[verifier::loop_isolation(false)]\n    pub fn update_at(&mut self, index: usize, prev_progress: Entry::Progress) -> (r: &Entry::Progress)\n        requires\n            index < old(self).entries.len(),\n            // [O3] the entry's progress did not go backwards from `prev_progress`\n            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),\n            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),\n        ensures self.entries.len() == old(self).entries.len(), self.voter_count == old(self).voter_count,\n            // [O4-Q] the invariant, given it held with the updated entry read at its previous progress\n            (old(self).inv_with(index as int, prev_progress) && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>()) ==> self.inv(),\n            *r == self.quorum_accepted, self.quorum_set == old(self).quorum_set,\n            old(self).wf() ==> forall|q: Entry::Progress| #[trigger] self.at_least(q) == old(self).at_least(q),   // it only reorders\n    {\n        let ghost pre = *self;   // [O4-Q]\n        let ghost cond = pre.inv_with(index as int, prev_progress) && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>();\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() >= &prev_progress,);\n\n        // No change, return early\n        if &prev_progress == self.entries[index].progress() {\n            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_same(pre, index as int); } }   // [O4-Q]\n            return &self.quorum_accepted;\n        }\n\n        // Learner does not grant a value.\n        // And it won't be moved up to adjust the order.\n        if index >= self.voter_count {\n            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } }   // [O4-Q]\n            return &self.quorum_accepted;\n        }\n\n        let prev_le_qa = prev_progress <= self.quorum_accepted;\n        let new_gt_qa = self.entries[index].progress() > &self.quorum_accepted;\n\n        // Sort and find the greatest value accepted by a quorum set.\n\n        let ghost mut mid = *self;   // [O4-Q] the state after the move, and where the entry went\n        let ghost mut r_g: int = index as int;\n        if new_gt_qa {\n            let new_index = self.move_up(index);\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_move_up_inv(pre, *self, index as int, prev_progress, new_index as int); } }   // [O4-Q]\n            proof { mid = *self; r_g = new_index as int; }   // [O4-Q]\n\n            if prev_le_qa {\n                // From high to low, find the max value that has constituted a quorum.\n                // [O2, T3] the bound `min(voter_count, entries.len())` equals `voter_count` (the voters are\n                // a prefix of the entries, kept by construction); it lets the index be proved locally\n                let voter_end = if self.voter_count < self.entries.len() { self.voter_count } else { self.entries.len() };\n                for i in new_index..voter_end\n                    invariant\n                        self.entries.len() == old(self).entries.len(),\n                        self.voter_count == old(self).voter_count,\n                        cond ==> self.inv(), self.quorum_set == old(self).quorum_set, voter_end <= self.voter_count,   // [O4-Q]\n                        self.entries@ == mid.entries@,\n                {\n                    let prog = self.entries[i].progress();\n\n                    // No need to recalculate an already quorum-accepted value.\n                    if prog <= &self.quorum_accepted {\n                        break;\n                    }\n\n                    // Ids of the target that has value GE `entries[i]`\n                    let mut it: Vec<Entry::Id> = Vec::new();\n                    for j in 0..i + 1\n                        invariant cond ==> it@.len() == j && forall|t: int| 0 <= t < j ==> #[trigger] it@[t] == self.entries[t].id_spec(),   // [O4-Q]\n                    {\n                        it.push(self.entries[j].id().clone());\n                    }\n\n                    let ghost b0 = *self;   // [O4-Q]\n                    self.stat.is_quorum_count = self.stat.is_quorum_count.wrapping_add(1);\n\n                    let ghost before = *self;   // [O4-Q]\n                    proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_frame(b0, before, -1, b0.quorum_accepted); } }   // [O4-Q]\n                    if self.quorum_set.is_quorum(it.iter()) {\n                        self.quorum_accepted = prog.clone();\n                        proof { if cond { crate::ports::openraft::coupling::quorum::lemma_prefix_ids_of(before, it@, i as int); crate::ports::openraft::coupling::quorum::lemma_scan_quorum(before, *self, i as int); } }   // [O4-Q]\n                        break;\n                    }\n                }\n            }\n        }\n\n        proof { if cond && !new_gt_qa { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } if new_gt_qa { if pre.wf() { crate::ports::openraft::coupling::quorum::lemma_rotate_at_least(pre, mid, r_g, index as int); } crate::ports::openraft::coupling::quorum::lemma_at_least_frame(*self, mid); } else { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(*self, pre); } }   // [O4-Q]\n        self.debug_assert_progress_valid();\n        &self.quorum_accepted\n    }\n", L_Q),
        ("    fn move_up(&mut self, index: usize) -> (r: usize)\n        requires index < old(self).entries.len(),\n        ensures\n            self.entries.len() == old(self).entries.len(),\n            self.voter_count == old(self).voter_count,\n            r <= index,\n    {\n",
         "    fn move_up(&mut self, index: usize) -> (r: usize)\n        requires index < old(self).entries.len(),\n        ensures\n            self.entries.len() == old(self).entries.len(),\n            self.voter_count == old(self).voter_count,\n            r <= index,\n"
         "            // [O4-Q] the entry at `index` moved to `r`, past entries below it, stopping at one not below it\n"
         "            self.entries@ == crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, r as int, index as int),\n"
         "            self.quorum_accepted == old(self).quorum_accepted, self.quorum_set == old(self).quorum_set,\n"
         "            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> forall|t: int| #![trigger old(self).entries[t]] r <= t < index ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[t].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less),\n"
         "            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() && r > 0 ==> !(<Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[r - 1].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less)),\n"
         "    {\n        let ghost mut m: int = index as int;   // [O4-Q] where the moving entry is\n"
         "        proof { assert(self.entries@ =~= crate::ports::openraft::coupling::quorum::rotated(self.entries@, index as int, index as int)); }\n", L_Q),
        ("        for i in (0..index).rev()\n            invariant\n                self.entries.len() == old(self).entries.len(),\n                self.voter_count == old(self).voter_count,\n        {\n            if self.entries[i].progress() < self.entries[i + 1].progress() {\n                crate::ports::openraft::shims::verus_glue::vec_swap(&mut self.entries, i, i + 1);\n            } else {\n                return i + 1;\n            }\n        }\n",
         "        for i in it: (0..index).rev()\n            invariant\n                self.entries.len() == old(self).entries.len(),\n                self.voter_count == old(self).voter_count,\n"
         "                m == index - it.index@, 0 <= m <= index,   // [O4-Q]\n"
         "                self.entries@ == crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, m, index as int),\n"
         "                self.quorum_accepted == old(self).quorum_accepted, self.quorum_set == old(self).quorum_set,\n"
         "                <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> forall|t: int| #![trigger old(self).entries[t]] m <= t < index ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[t].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less),\n"
         "        {\n            if self.entries[i].progress() < self.entries[i + 1].progress() {\n                crate::ports::openraft::shims::verus_glue::vec_swap(&mut self.entries, i, i + 1);\n"
         "                proof { assert(self.entries@ =~= crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, i as int, index as int)); m = i as int; }   // [O4-Q]\n"
         "            } else {\n                return i + 1;\n            }\n        }\n", L_Q),
        # [O4-Q] with no old entries, every voter entry is a fresh one (`default_entry`'s result)
        (") ==> r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)\n",
         ") ==> r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)\n"
         "            old(old_entries)@ == Map::<Entry::Id, Entry>::empty() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.voter_count as int),\n", L_Q),
        ("        let voter_ids = quorum_set.ids();\n",
         "        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }   // [O4-Q]\n        let ghost fresh = old_entries@ == Map::<Entry::Id, Entry>::empty() && vstd::laws_cmp::obeys_cmp::<Entry::Id>();   // [O4-Q]\n        let voter_ids = quorum_set.ids();\n", L_Q),
        ("        for id in voter_ids_snap.iter()\n            invariant forall|id: Entry::Id| default_entry.requires((id,)),\n        {\n",
         "        for id in voter_ids_snap.iter()\n            invariant forall|id: Entry::Id| default_entry.requires((id,)),\n"
         "                fresh ==> old_entries@ == Map::<Entry::Id, Entry>::empty() && crate::ports::openraft::coupling::quorum::all_fresh(default_entry, entries@, entries.len() as int),   // [O4-Q]\n"
         "        {\n", L_Q),
        ("        crate::ports::openraft::shims::verus_glue::sort_progress_desc(&mut entries);   // [O4-Q, T6] the sort with its closure, in the glue\n        let ghost sorted = entries@;   // [O4-Q]\n",
         "        let ghost presort = entries@;   // [O4-Q]\n"
         "        crate::ports::openraft::shims::verus_glue::sort_progress_desc(&mut entries);   // [O4-Q, T6] the sort with its closure, in the glue\n        let ghost sorted = entries@;   // [O4-Q]\n"
         "        proof { if fresh { crate::ports::openraft::coupling::quorum::lemma_perm_member(presort, sorted); crate::ports::openraft::coupling::quorum::lemma_fresh_perm(default_entry, presort, sorted); } }   // [O4-Q]\n", L_Q),
        ("        r   // [O4-Q, T3]\n",
         "        proof { if fresh { assert forall|t: int| #![trigger r.entries@[t]] 0 <= t < voter_count implies crate::ports::openraft::coupling::quorum::is_fresh(default_entry, r.entries@[t]) by { assert(r.entries@.subrange(0, voter_count as int)[t] == r.entries@[t]); assert(sorted[t] == r.entries@[t]); } } }   // [O4-Q]\n"
         "        r   // [O4-Q, T3]\n", L_Q),
        (") ==> r.inv(),   // [O4-Q]\n    {\n        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();\n",
         ") ==> r.inv(),   // [O4-Q]\n"
         "            vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.voter_count as int),   // [O4-Q] fresh entries\n"
         "    {\n        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();\n", L_Q),
        # [O4-Q, T3] `new_from`'s parameter `old` renamed: Verus reads `old(..)` as the pre-state, so no contract could name it
        ("        old: &mut BTreeMap<Entry::Id, Entry>,\n",
         "        old_entries: &mut BTreeMap<Entry::Id, Entry>,   // [O4-Q, T3] renamed from `old` (Verus's pre-state function)\n",
         "T3 (rename: the identifier `old` clashes with Verus's `old`)"),
        ("            entries.push(match old.remove(id) {\n",
         "            entries.push(match old_entries.remove(id) {   // [O4-Q, T3] the renamed parameter\n",
         "T3 (rename: the identifier `old` clashes with Verus's `old`)", 2),
        # [O4-Q, T3] the entry constructor is an `Fn` (every caller passes one: `IdVal::new_default`, the leader's
        # `|id| ProgressEntry::empty(..)`); as an `FnMut`, Verus would let each call change it, and no result could be
        # tied to the closure passed in
        ("        mut default_entry: impl FnMut(Entry::Id) -> Entry,\n",
         "        default_entry: impl Fn(Entry::Id) -> Entry,   // [O4-Q, T3] `FnMut` narrowed to `Fn`\n", "T3 (bound narrowed: every caller passes an `Fn`; Verus models a `FnMut`'s state as changing at each call)"),
        ("        default_entry: impl FnMut(Entry::Id) -> Entry,\n",
         "        default_entry: impl Fn(Entry::Id) -> Entry,   // [O4-Q, T3] `FnMut` narrowed to `Fn`\n", "T3 (bound narrowed: every caller passes an `Fn`; Verus models a `FnMut`'s state as changing at each call)", 2),
        ("r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)\n",
         "r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)\n            r.quorum_set == quorum_set,   // [O4-3]\n", L_Q),
        ("vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.voter_count as int),   // [O4-Q] fresh entries\n",
         "vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.voter_count as int),   // [O4-Q] fresh entries\n            r.quorum_set == quorum_set,   // [O4-3]\n", L_Q),
        ("            old(self).wf() ==> forall|q: Entry::Progress| #[trigger] self.at_least(q) == old(self).at_least(q),   // it only reorders\n",
         "            old(self).wf() ==> forall|q: Entry::Progress| #[trigger] self.at_least(q) == old(self).at_least(q),   // it only reorders\n"
         "            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() ==> (self.quorum_accepted == old(self).quorum_accepted || self.qa_of_voter()),   // [O4-3] a new accepted value is a voter's\n"
         "            old(self).wf() ==> crate::ports::openraft::coupling::quorum::members_of(self.entries@.take(self.voter_count as int), old(self).entries@.take(old(self).voter_count as int)),   // [O4-3] the voters are the old ones, reordered\n", L_Q),
        ("                        cond ==> self.inv(), self.quorum_set == old(self).quorum_set, voter_end <= self.voter_count,   // [O4-Q]\n",
         "                        cond ==> self.inv(), self.quorum_set == old(self).quorum_set, voter_end <= self.voter_count,   // [O4-Q]\n"
         "                        self.quorum_accepted == old(self).quorum_accepted,   // [O4-3]\n", L_Q),
        ("                        self.quorum_accepted = prog.clone();\n",
         "                        self.quorum_accepted = prog.clone();\n"
         "                        proof { if crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() { assert(self.entries@[i as int].progress_spec() == self.quorum_accepted); } }   // [O4-3]\n", L_Q),
        ("        self.debug_assert_progress_valid();\n        &self.quorum_accepted\n    }\n",
         "        proof { if new_gt_qa && pre.wf() { crate::ports::openraft::coupling::quorum::lemma_rotated_members(pre.entries@, r_g, index as int, pre.voter_count as int); } else { crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); } }   // [O4-3]\n        self.debug_assert_progress_valid();\n        &self.quorum_accepted\n    }\n", L_Q),
        ("            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_same(pre, index as int); } }   // [O4-Q]\n            return &self.quorum_accepted;\n",
         "            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_same(pre, index as int); } crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); }   // [O4-Q]\n            return &self.quorum_accepted;\n", L_Q),
        ("            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } }   // [O4-Q]\n            return &self.quorum_accepted;\n",
         "            self.debug_assert_progress_valid();\n            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); }   // [O4-Q]\n            return &self.quorum_accepted;\n", L_Q),
        ('        ensures self.entries.len() == old(self).entries.len(), r < self.entries.len(), self.voter_count == old(self).voter_count,\n    {\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() <= &prev_progress);',
         '        ensures self.entries.len() == old(self).entries.len(), r < self.entries.len(), self.voter_count == old(self).voter_count,\n            !(index < old(self).voter_count && <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) == Some(core::cmp::Ordering::Less)) ==> *self == *old(self),   // [O4-7] nothing moved back: nothing moves\n    {\n        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() <= &prev_progress);', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "engine/log_id_list.rs"): [
        # [O4-2] what an append does to the keys (a push, or the same leader's last key moved up), and to the leaders
        ("            old(res).len() > 0 ==> res[0].index >= old(res)[0].index, old(res).len() == 0 ==> res[0] == log_id,\n",
         "            old(res).len() > 0 ==> res[0].index >= old(res)[0].index, old(res).len() == 0 ==> res[0] == log_id,\n"
         "            if old(res).len() > 0 && old(res)@.last().leader_id == log_id.leader_id { res@ == old(res)@.update(old(res).len() - 1, log_id) } else { res@ == old(res)@.push(log_id) },\n", L_INV),
        ("        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),\n",
         "        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),\n"
         "            if old(self).key_log_ids.len() > 0 && old(self).key_log_ids@.last().leader_id == new_log_id.leader_id { self.key_log_ids@ == old(self).key_log_ids@.update(old(self).key_log_ids.len() - 1, new_log_id) } else { self.key_log_ids@ == old(self).key_log_ids@.push(new_log_id) },\n", L_INV),
        ("        ensures self.wf(), self.last_spec() == Some(LogId { leader_id: new_ids.committed_leader_id, index: new_ids.last }), self.purged == old(self).purged\n",
         "        ensures self.wf(), self.last_spec() == Some(LogId { leader_id: new_ids.committed_leader_id, index: new_ids.last }), self.purged == old(self).purged,\n"
         "            self.keeps_leaders(*old(self)), self.new_range_at(old(self).last_index_view(), new_ids.last as int, new_ids.committed_leader_id),   // [O4] the leaders at the indices\n"
         "            old(self).last_spec() is Some ==> self.at_view(0) == old(self).at_view(0),   // [O4-4] the initialization entry stays\n", L_INV),
        ("        if first.index() <= last.index() {\n            self.append(first.clone());\n\n            if last != first {\n                self.append(last);\n            }\n        }\n",
         "        let ghost s0 = *self;   // [O4]\n        let ghost lg = last;   // [O4]\n"
         "        if first.index() <= last.index() {\n            self.append(first.clone());\n\n            if last != first {\n                self.append(last);\n            }\n"
         "            proof {   // [O4] the two appends are one append of `last` (a leader keeps one key)\n"
         "                let k0 = s0.key_log_ids@;\n"
         "                if k0.len() > 0 && k0.last().leader_id == lg.leader_id { assert(self.key_log_ids@ =~= k0.update(k0.len() - 1, lg)); }\n"
         "                else { assert(self.key_log_ids@ =~= k0.push(lg)); }\n"
         "            }\n"
         "        }\n"
         "        proof {   // [O4]\n"
         "            s0.lemma_append_leaders(*self, lg);\n"
         "            crate::ports::openraft::coupling::view::lemma_append_view(s0, *self, lg); reveal(crate::ports::openraft::coupling::view::appended_view);   // [O4-4]\n"
         "            assert(s0 == *old(self));\n"
         "            assert(lg.index == new_ids.last && lg.leader_id == new_ids.committed_leader_id);\n"
         "        }\n", L_REC),
        # [O4-4] the log id at an index, as `at_view` states it (the list well formed)
        ("    pub(crate) fn ref_at(&self, index: u64) -> Option<RefLogId<'_, CLID>> {\n",
         "    pub(crate) fn ref_at(&self, index: u64) -> (r: Option<RefLogId<'_, CLID>>)\n"
         "        ensures (self.wf() && self.last_index_view() < u64::MAX) ==> match r { Some(x) => self.at_view(index as int) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.at_view(index as int) is None },   // [O4-4]\n"
         "    {\n        proof { reveal(LogIdList::wf); }   // [O4-4]\n", L_Q),
        ("        let res = crate::ports::openraft::shims::verus_glue::binary_search_by_index(&self.key_log_ids, index);\n\n        // With last-per-leader",
         "        proof { assert(self.wf() ==> crate::ports::openraft::shims::verus_glue::index_ascends(self.key_log_ids@)); }   // [O4-4]\n"
         "        let res = crate::ports::openraft::shims::verus_glue::binary_search_by_index(&self.key_log_ids, index);\n\n        // With last-per-leader", L_Q),
        ("                if i >= self.key_log_ids.len() {\n                    return None; // Index beyond last log\n",
         "                if i >= self.key_log_ids.len() {\n"
         "                    proof { if self.wf() && self.last_index_view() < u64::MAX { if self.key_log_ids.len() > 0 { assert(self.key_log_ids@[self.key_log_ids.len() - 1].index < index); } if let Some(p) = self.purged { assert(p.index < index); } if self.key_log_ids.len() > 0 { assert(self.last_index_view() < index); } } }   // [O4-4] every key is below `index`: beyond the last\n"
         "                    return None; // Index beyond last log\n", L_Q),
        ("        if index < range_start {\n            return None;\n        }\n\n        Some(RefLogId::new(self.key_log_ids[i].committed_leader_id(), index))\n",
         "        proof {   // [O4-4] the key found is the first at or above `index`, so it covers it\n"
         "            if self.wf() {\n"
         "                assert forall|j: int| 0 <= j < i implies (#[trigger] self.key_log_ids@[j]).index < index by {\n"
         "                    if res is Ok { crate::ports::openraft::coupling::view::lemma_seq_ascend(self.key_log_ids@, j, i as int); }\n"
         "                }\n"
         "                if i > 0 { assert(self.key_log_ids@[i - 1].index < index); }\n"
         "                crate::ports::openraft::coupling::view::lemma_leader_in_search(self.key_log_ids@, index as int, i as int);\n"
         "                if i < self.key_log_ids.len() - 1 { crate::ports::openraft::coupling::view::lemma_seq_ascend(self.key_log_ids@, i as int, self.key_log_ids.len() - 1); }\n"
         "            }\n"
         "        }\n"
         "        if index < range_start {\n            return None;\n        }\n\n        Some(RefLogId::new(self.key_log_ids[i].committed_leader_id(), index))\n", L_Q),
        # [O4-4] truncation: the log ids below `at` kept, none at or above it
        ("    pub(crate) fn truncate(&mut self, at: u64) {\n        // Special case: truncate everything from index 0\n        if at == 0 {\n            self.key_log_ids.clear();\n            return;\n        }\n",
         "    pub(crate) fn truncate(&mut self, at: u64)\n"
         "        ensures (old(self).wf() && old(self).last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && match old(self).purged { Some(p) => p.index < at, None => true }) ==> (self.wf() && self.purged == old(self).purged\n"
         "            && (forall|j: int| #![trigger self.at_view(j)] j < at ==> self.at_view(j) == old(self).at_view(j))\n"
         "            && (forall|j: int| #![trigger self.at_view(j)] j >= at ==> self.at_view(j) is None)\n"
         "            && (at as int <= old(self).last_index_view() ==> (self.last_index_view() == at - 1 || (self.key_log_ids.len() == 0 && self.purged is None)))\n"
         "            && ((at >= 1 && at as int <= old(self).last_index_view()) ==> self.last_index_view() == at - 1)),   // [O4-4]\n"
         "    {\n        proof { reveal(LogIdList::wf); }   // [O4-4]\n        let ghost pre = *self;   // [O4-4]\n"
         "        // Special case: truncate everything from index 0\n        if at == 0 {\n            self.key_log_ids.clear();\n            return;\n        }\n", L_Q),
        ("                if i == self.key_log_ids.len() {\n                    return; // Beyond all entries, nothing to truncate\n",
         "                if i == self.key_log_ids.len() {\n"
         "                    proof { if pre.wf() && pre.last_index_view() < u64::MAX { if self.key_log_ids.len() > 0 { assert(self.key_log_ids@[self.key_log_ids.len() - 1].index < at); } } }   // [O4-4] every key is below `at`\n"
         "                    return; // Beyond all entries, nothing to truncate\n", L_Q),
        ("            self.key_log_ids.truncate(i);\n        }\n    }\n\n    /// Purge log ids",
         "            self.key_log_ids.truncate(i);\n        }\n"
         "        proof {   // [O4-4]\n"
         "            if pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (match pre.purged { Some(p) => p.index < at, None => true }) {\n"
         "                assert(crate::ports::openraft::coupling::view::keys_ascend(pre.key_log_ids@));\n"
         "                assert forall|j: int| 0 <= j < i implies (#[trigger] pre.key_log_ids@[j]).index < at by {\n"
         "                    if res is Ok { crate::ports::openraft::coupling::view::lemma_seq_ascend(pre.key_log_ids@, j, i as int); }\n"
         "                }\n"
         "                crate::ports::openraft::coupling::view::lemma_truncate_view(pre, *self, at as int, i as int);\n"
         "            }\n"
         "        }\n"
         "    }\n\n    /// Purge log ids", L_Q),
        ("            self.key_log_ids.push(LogId::<CLID>::new(truncated_leader, at - 1));\n        } else {\n            // Truncation is before or at entry i's start, remove it entirely\n            self.key_log_ids.truncate(i);\n",
         "            self.key_log_ids.push(LogId::<CLID>::new(truncated_leader, at - 1));\n"
         "            proof { if crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() { assert(self.key_log_ids@ =~= pre.key_log_ids@.take(i as int).push(LogId { leader_id: pre.key_log_ids@[i as int].leader_id, index: (at - 1) as u64 })); } }   // [O4-4]\n"
         "        } else {\n            // Truncation is before or at entry i's start, remove it entirely\n            self.key_log_ids.truncate(i);\n"
         "            proof { assert(self.key_log_ids@ =~= pre.key_log_ids@.take(i as int)); }   // [O4-4]\n", L_Q),
        # [O4-4] appends and extensions, in `at_view` terms
        ("        Self::push_key_log_id(&mut self.key_log_ids, new_log_id);\n        proof { assert(self.wf()) by { reveal(LogIdList::wf); } }   // [O3] the purged id stays below the first key\n    }\n",
         "        Self::push_key_log_id(&mut self.key_log_ids, new_log_id);\n        proof { assert(self.wf()) by { reveal(LogIdList::wf); } }   // [O3] the purged id stays below the first key\n"
         "        proof { reveal(LogIdList::wf); crate::ports::openraft::coupling::view::lemma_append_view(*old(self), *self, new_log_id); }   // [O4-4]\n    }\n", L_Q),
        ("        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),\n",
         "        ensures self.last_spec() == Some(new_log_id), self.purged == old(self).purged, self.key_log_ids.len() > 0, self.wf(),\n            crate::ports::openraft::coupling::view::appended_view(*old(self), *self, new_log_id),   // [O4-4]\n", L_Q),
        ("        ensures self.wf(), self.purged == old(self).purged, new_ids.len() > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[new_ids.len() - 1])), new_ids.len() == 0 ==> *self == *old(self)\n",
         "        ensures self.wf(), self.purged == old(self).purged, new_ids.len() > 0 ==> self.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_ids[new_ids.len() - 1])), new_ids.len() == 0 ==> *self == *old(self),\n"
         "            crate::ports::openraft::coupling::view::consecutive_after(*old(self), new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))) ==> crate::ports::openraft::coupling::view::extended_view(*old(self), *self, new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))),   // [O4-4]\n", L_Q),
        ("                self.wf(), self.purged == old(self).purged, i == 0 ==> *self == *old(self),\n        {\n            self.append(new_ids[i].to_log_id());\n        }\n",
         "                self.wf(), self.purged == old(self).purged, i == 0 ==> *self == *old(self),\n"
         "                ids == new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x)), ids.len() == new_ids.len(),\n"
         "                crate::ports::openraft::coupling::view::consecutive_after(*old(self), ids) ==> crate::ports::openraft::coupling::view::extended_view(*old(self), *self, ids.take(i as int)),   // [O4-4]\n"
         "        {\n"
         "            let ghost mid = *self;   // [O4-4]\n"
         "            let x = new_ids[i].to_log_id();   // [O4-4, T3] the appended id named for the proof\n"
         "            proof { assert(ids[i as int] == crate::ports::openraft::log_id::log_id_of(new_ids@[i as int])); assert(x == ids[i as int]); }   // [O4-4]\n"
         "            self.append(x);\n"
         "            proof { if crate::ports::openraft::coupling::view::consecutive_after(*old(self), ids) { crate::ports::openraft::coupling::view::lemma_extend_iter(*old(self), mid, *self, ids, i as int); } }   // [O4-4]\n"
         "        }\n"
         "        proof { assert(ids.take(new_ids.len() as int) =~= ids); }   // [O4-4]\n", L_Q),
        ("        // [O3, T3] the by-value `for` written as an index loop, so that the position carries the invariant\n        for i in 0..new_ids.len()\n",
         "        let ghost ids = new_ids@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x));   // [O4-4]\n        proof { crate::ports::openraft::coupling::view::lemma_extended_empty(*self, ids); }   // [O4-4]\n        // [O3, T3] the by-value `for` written as an index loop, so that the position carries the invariant\n        for i in 0..new_ids.len()\n", L_Q),
        ('    pub(crate) fn purge(&mut self, upto: &LogId<CLID>)\n        requires crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), upto.index >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.last_spec()) ==> match self.last_spec() { None => true, Some(l) => <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(upto, &l) == Some(core::cmp::Ordering::Greater) },\n    {\n        proof { reveal(LogIdList::wf); }\n        let upto_index = upto.index();\n',
         '    pub(crate) fn purge(&mut self, upto: &LogId<CLID>)\n        requires crate::ports::openraft::shims::verus_glue::clid_ok::<CLID>(), upto.index >= <Option<LogId<CLID>> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.last_spec()) ==> match self.last_spec() { None => true, Some(l) => <LogId<CLID> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(upto, &l) == Some(core::cmp::Ordering::Greater) },\n        ensures (old(self).wf() && old(self).last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= old(self).last_index_view() && old(self).at_view(upto.index as int) == Some(*upto)) ==> (self.wf() && self.purged == Some(*upto)\n            && (forall|j: int| #![trigger self.at_view(j)] j >= upto.index ==> self.at_view(j) == old(self).at_view(j))\n            && (forall|j: int| #![trigger self.at_view(j)] j < upto.index ==> self.at_view(j) is None)\n            && self.last_index_view() == old(self).last_index_view()),   // [O4-5] a purge to a held id\n            (old(self).wf() && old(self).last_index_view() < u64::MAX && (old(self).purged matches Some(p) && upto.index <= p.index)) ==> *self == *old(self),\n            (crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && ((upto.index as int) > old(self).last_index_view() || old(self).last_spec() is None)) ==> (self.purged == Some(*upto) && self.key_log_ids@.len() == 0),   // [O4-5] past the last id   // [O4-5] nothing below the purged id\n    {\n        proof { reveal(LogIdList::wf); }\n        let ghost pre = *self;   // [O4-5]\n        let upto_index = upto.index();\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        // Already purged further - nothing to do\n        if upto_index < self.first_index() {\n            return;\n        }\n',
         '        // Already purged further - nothing to do\n        if upto_index < self.first_index() {\n            proof { if (pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= pre.last_index_view() && pre.at_view(upto.index as int) == Some(*upto)) { assert(pre.purged == Some(*upto)); } }   // [O4-5] only the purged id is held below the first index\n            return;\n        }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('            Err(i) => {\n                // upto.index is between entries: entries 0..i are purged\n                self.key_log_ids = self.key_log_ids.split_off(i);\n            }\n        }\n\n        self.purged = Some(upto.clone());\n    }\n',
         '            Err(i) => {\n                // upto.index is between entries: entries 0..i are purged\n                self.key_log_ids = self.key_log_ids.split_off(i);\n            }\n        }\n\n        self.purged = Some(upto.clone());\n        proof {   // [O4-5]\n            if (pre.wf() && pre.last_index_view() < u64::MAX && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>() && (upto.index as int) <= pre.last_index_view() && pre.at_view(upto.index as int) == Some(*upto)) {\n                let ks = pre.key_log_ids@;\n                assert(crate::ports::openraft::coupling::view::keys_ascend(ks));\n                let k: int = match res { Ok(i) => i as int + 1, Err(i) => i as int };\n                assert forall|x: int| 0 <= x < k implies (#[trigger] ks[x]).index <= upto.index by {\n                    if let Ok(i) = res { if x < i { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, x, i as int); } }\n                }\n                assert forall|x: int| k <= x < ks.len() implies (#[trigger] ks[x]).index > upto.index by {\n                    match res {\n                        Ok(i) => { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, i as int, x); }\n                        Err(i) => { if x > i { crate::ports::openraft::coupling::view::lemma_seq_ascend(ks, i as int, x); } }\n                    }\n                }\n                assert(self.key_log_ids@ =~= ks.subrange(k, ks.len() as int));\n                crate::ports::openraft::coupling::view::lemma_purge_view(pre, *self, *upto, k);\n            }\n        }\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        if upto_index >= self.last().next_index() {\n',
         '        if upto_index >= self.last().next_index() {\n            proof {   // [O4-5] a target at or below the purged id lies below the last id\n                if pre.wf() && pre.last_index_view() < u64::MAX && (pre.purged matches Some(p) && upto.index <= p.index) {\n                    if pre.key_log_ids.len() > 1 { crate::ports::openraft::coupling::view::lemma_seq_ascend(pre.key_log_ids@, 0, pre.key_log_ids.len() - 1); }\n                    if pre.key_log_ids.len() > 0 { assert(pre.key_log_ids@[pre.key_log_ids.len() - 1] == pre.key_log_ids@.last()); assert(pre.key_log_ids[pre.key_log_ids.len() - 1].index >= pre.key_log_ids[0].index); }\n                    assert(pre.last_index_view() >= pre.purged.unwrap().index as int);\n                }\n            }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('&& l.last == self.last_spec().unwrap().index && l.first <= l.last },\n',
         "&& l.last == self.last_spec().unwrap().index && l.first <= l.last\n            && self.at_view(l.first as int) == Some(LogId { leader_id: l.committed_leader_id, index: l.first }) },   // [O4-7] the run's first index is the last leader's\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            if l == 1 { if let Some(p) = self.purged { assert(p.index < self.key_log_ids[0].index); } }\n        }\n',
         "            if l == 1 { if let Some(p) = self.purged { assert(p.index < self.key_log_ids[0].index); } }\n        }\n        proof {   // [O4-7] the run's first index lies past the previous key: it is the last leader's\n            if l >= 2 {\n                if l > 2 { self.lemma_keys_ascend(0, l as int - 2); }\n                assert(crate::ports::openraft::coupling::view::leader_in(self.key_log_ids@, first_index as int) == self.key_log_ids@.last().leader_id);\n            }\n        }\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "entry/raft_payload.rs"): [
        ("    fn blank() -> Self;\n",
         "    /// [O4] What `blank` returns, in specifications.\n    spec fn blank_spec() -> Self;\n\n    fn blank() -> (r: Self)\n        ensures r == Self::blank_spec();\n", L_INV),
    ],
    ("openraft", "entry/payload.rs"): [
        ("    fn blank() -> Self {\n        EntryPayload::Blank\n    }\n",
         "    open spec fn blank_spec() -> Self { EntryPayload::Blank }   // [O4]\n\n    fn blank() -> (r: Self)\n        ensures r == Self::blank_spec(),   // [O4] the impl repeats the trait's ensures (a struct-literal tail)\n    {\n        EntryPayload::Blank\n    }\n", L_INV),
    ],
    ("openraft", "engine/handler/establish_handler/mod.rs"): [
        ("        ensures\n            r ==> ((*leader) matches Some(l)",
         "        ensures\n            *old(leader) is None ==> r,   // [O4]\n            r ==> ((*leader) matches Some(l)", L_INV),
        ("&& (*l).last_log_id == candidate.last_log_id),\n",
         "&& (*l).last_log_id == candidate.last_log_id\n                && (*l).progress.quorum_set == candidate.quorum_set\n                && forall|j: int| 0 <= j < (*l).progress.voter_count ==> (#[trigger] (*l).progress.entries@[j]).matching is None),   // [O4-3] its voters match nothing\n", L_Q),
        ("        let new_leader = candidate.into_leader();\n",
         "        proof { crate::ports::openraft::coupling::quorum::lemma_clone_qs(); }   // [O4-3]\n        let new_leader = candidate.into_leader();\n", L_Q),
        ('                && forall|j: int| 0 <= j < (*l).progress.voter_count ==> (#[trigger] (*l).progress.entries@[j]).matching is None),   // [O4-3] its voters match nothing\n',
         '                && (forall|j: int| 0 <= j < (*l).progress.voter_count ==> (#[trigger] (*l).progress.entries@[j]).matching is None)   // [O4-3] its voters match nothing\n                && (*l).noop_log_id.leader_id == candidate.vote.leader_id   // [O4-7] the blank entry\n                && match candidate.last_log_id { None => (*l).noop_log_id.index == 0, Some(x) => if x.leader_id == candidate.vote.leader_id { (*l).noop_log_id == x } else { (*l).noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) } }),\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "progress/entry/mod.rs"): [
        ("        ensures log_state.vote == old(log_state).vote, log_state.log_ids == old(log_state).log_ids, log_state.membership_state == old(log_state).membership_state, log_state.io_state == old(log_state).io_state,\n",
         "        ensures log_state.vote == old(log_state).vote, log_state.log_ids == old(log_state).log_ids, log_state.membership_state == old(log_state).membership_state, log_state.io_state == old(log_state).io_state,\n            self.id == old(self).id, self.matching == old(self).matching,   // [O4-3] only the inflight state changes\n", L_Q),
        ("    pub(crate) fn empty(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, stream_id: StreamId, end: u64) -> Self {\n",
         "    pub(crate) fn empty(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, stream_id: StreamId, end: u64) -> (r: Self)\n        ensures r.id == id, r.matching is None,   // [O4-3]\n    {\n", L_Q),
    ],
    ("openraft", "engine/handler/replication_handler/mod.rs"): [
        ("leader.progress.voter_count == old(leader).progress.voter_count, leader.clock_progress == old(leader).clock_progress,", "leader.progress.voter_count == old(leader).progress.voter_count, leader.clock_progress == old(leader).clock_progress, leader.progress.quorum_accepted == old(leader).progress.quorum_accepted, leader.progress.quorum_set == old(leader).progress.quorum_set, forall|j: int| 0 <= j < n ==> (#[trigger] leader.progress.entries@[j]).id == old(leader).progress.entries@[j].id && leader.progress.entries@[j].matching == old(leader).progress.entries@[j].matching,", L_Q, 2),
        ("    pub(crate) fn initiate_replication(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput)\n        requires leader.wf(),\n        ensures ",
         "    pub(crate) fn initiate_replication(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput)\n        requires leader.wf(),\n        ensures leader.progress.same_values(old(leader).progress),   // [O4-3]\n            ", L_Q),
        ("    pub(crate) fn rebuild_replication_streams(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, close_old: bool)\n        requires leader.wf(),\n        ensures ",
         "    pub(crate) fn rebuild_replication_streams(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, close_old: bool)\n        requires leader.wf(),\n        ensures leader.progress.same_values(old(leader).progress),   // [O4-3]\n            ", L_Q),
        ("        output.push_command(Command::RebuildReplicationStreams {\n",
         "        proof { crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress); }   // [O4-3] only the entries' inflight state changed\n        output.push_command(Command::RebuildReplicationStreams {\n", L_Q),
        ("                }\n            }\n        }\n    }\n\n    pub(crate) fn send_to_target(",
         "                }\n            }\n        }\n        proof { crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress); }   // [O4-3] only the entries' inflight state changed\n    }\n\n    pub(crate) fn send_to_target(", L_Q),
        ("        proof { reveal(RaftState::wf); }\n        let em = state.membership_state.effective();\n",
         "        proof { reveal(RaftState::wf); }\n        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id(); }   // [O4-3]\n        let em = state.membership_state.effective();\n", L_Q),
        # [O4-3] the commit rule: a success acknowledgement (LHandleAppendResponse), the commit (LAdvanceCommitIndex)
        ("        inflight_id: Option<InflightId>,\n    ) {\n        crate::ports::openraft::shims::tracing::debug!(\"{}: node_id: {}, log_id: {}\", func_name!(), node_id, log_id.display());\n",
         "        inflight_id: Option<InflightId>,\n    )\n"
         "        requires\n"
         "            crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(),   // [O4-3]\n"
         "            log_id matches Some(m) ==> old(state).lid_in(m),   // [K row 34] the acknowledged id is one this leader sent\n"
         "            (node_id == old(config).id && log_id is Some) ==> log_id.unwrap().index as int <= old(state).gs.durable_g@,   // this node's own: flushed (LFlush)\n"
         "            node_id != old(config).id ==> old(state).universe().contains(node_id),   // [K row 34]\n"
         "        ensures crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(), state.log_ids == old(state).log_ids,   // [O4-5] the log ids stay\n"
         "    {\n        crate::ports::openraft::shims::tracing::debug!(\"{}: node_id: {}, log_id: {}\", func_name!(), node_id, log_id.display());\n"
         "        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output));   // [O4-3]\n"
         "        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id(); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n", L_REC),
        ("        let prev_progress = leader.progress.entries[index].matching.clone();\n        leader.progress.entries[index].new_updater(&*config).update_matching(log_id, inflight_id);\n",
         "        let prev_progress = leader.progress.entries[index].matching.clone();\n        leader.progress.entries[index].new_updater(&*config).update_matching(log_id, inflight_id);\n"
         "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(34, leader.progress.entries@[index as int].id == node_id && (leader.progress.entries@[index as int].matching == prev_progress || (leader.progress.entries@[index as int].matching == log_id && crate::ports::openraft::coupling::quorum::p_gt(log_id, prev_progress)))); }   // [O4-3, S row 34] the updater (a returned `&mut` handle) keeps the id and moves matching up to `log_id`, or leaves it\n"
         "        let ghost mid_l = *leader;   // [O4-3]\n"
         "        // [O4-3] (ghost) the acknowledgement: LHandleAppendResponse, where the spec's match index is below it\n"
         "        let ghost u = state.universe();\n"
         "        let ghost rec = leader.progress.entries@[index as int].matching != prev_progress && node_id != config.id && (!state.gs.match_g@.contains_key(crate::ports::openraft::coupling::rank::rank(u, node_id) as u64) || (state.gs.match_g@[crate::ports::openraft::coupling::rank::rank(u, node_id) as u64] as int) < (log_id.unwrap().index as int));\n"
         "        proof { if rec { crate::ports::openraft::coupling::rank::lemma_rank_bounds(u, node_id); assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(state.glog())); } }\n"
         "        state.ghost_append_resp(Ghost(rec), Ghost(crate::ports::openraft::coupling::rank::rank(u, node_id)), Ghost(if log_id is Some { log_id.unwrap().index as int } else { 0 }));\n", L_REC),
        ("        proof { crate::ports::openraft::shims::verus_glue::boundary_row(11, leader.progress.entries[index as int].id == node_id); }   // [O3, B row 11]\n",
         "", L_REC),
        ("        proof { crate::ports::openraft::shims::verus_glue::boundary_row(16, <Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&leader.progress.entries[index as int]), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)); }   // [O3, B row 16]\n",
         "        proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); crate::ports::openraft::coupling::quorum::lemma_inv_with_update(e0.leader.unwrap().progress, leader.progress, index as int); }   // [O4-3] B row 16 follows from S row 34\n", L_REC),
        ("        let quorum_accepted = quorum_accepted.clone();\n",
         "        let quorum_accepted = quorum_accepted.clone();\n"
         "        proof { crate::ports::openraft::engine::Engine::lemma_after_ack(e0, mid_l, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), index as int, node_id, log_id, rec); }   // [O4-3]\n", L_REC),
        ("    pub(crate) fn try_commit_quorum_accepted(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, granted: Option<LogIdOf>) {\n",
         "    pub(crate) fn try_commit_quorum_accepted(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, granted: Option<LogIdOf>)\n"
         "        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), granted == old(leader).progress.quorum_accepted,   // [O4-3]\n"
         "        ensures crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(), state.log_ids == old(state).log_ids,   // [O4-5] the log ids stay\n"
         "    {\n        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output));   // [O4-3]\n        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }\n", L_REC),
        ("        state.update_local_committed(&granted);\n",
         "        state.update_local_committed(&granted);\n"
         "        // [O4-3] (ghost) the commit: LAdvanceCommitIndex, then the streams' messages again (§2.7)\n"
         "        let ghost adv = crate::ports::openraft::coupling::quorum::p_gt(granted, e0.state.io_state.apply_progress.accepted);\n"
         "        proof {\n"
         "            if adv { e0.lemma_commit_guard(granted.unwrap()); assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(e0.state.glog())); }\n"
         "            crate::ports::openraft::coupling::rank::lemma_rank_bounds(state.universe(), config.id);\n"
         "            assert(state.wf()) by { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }\n"
         "        }\n"
         "        let ghost st_mid = *state;\n"
         "        state.ghost_advance_commit(Ghost(adv), Ghost(if adv { granted.unwrap().index as int } else { 0 }));\n"
         "        state.ghost_send_all();\n"
         "        let ghost o1 = *output;\n", L_REC),
        ("                committed: state.cluster_committed().cloned(),\n            });\n        }\n    }\n",
         "                committed: state.cluster_committed().cloned(),\n            });\n        }\n"
         "        proof { RaftState::lemma_wf_gs(&st_mid, &*state); crate::ports::openraft::engine::Engine::lemma_after_commit(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), if adv { granted.unwrap() } else { arbitrary() }, adv); }   // [O4-3]\n"
         "    }\n", L_REC),
        ("        repl_res: Result<ReplicationResult, String>,\n        inflight_id: Option<InflightId>,\n    ) {\n",
         "        repl_res: Result<ReplicationResult, String>,\n        inflight_id: Option<InflightId>,\n    )\n"
         "        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), old(state).ack_ok(old(config).id, target, repl_res),   // [O4-3; K row 34]\n"
         "    {\n", L_REC),
        ("    pub(crate) fn update_local_progress(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, upto: Option<LogIdOf>) {\n",
         "    pub(crate) fn update_local_progress(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, upto: Option<LogIdOf>)\n"
         "        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), upto matches Some(m) ==> old(state).lid_in(m),   // [O4-3; K row 35] a flushed io of this leader names a log id of its log\n"
         "        ensures crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(),\n"
         "    {\n", L_REC),
        ("            leader.progress.entries[index].data.inflight = Inflight::probe(None, upto.clone(), inflight_id);\n",
         "            let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-3]\n"
         "            proof { assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(state.glog())); assert(state.log_ids_agree()); }\n"
         "            state.ghost_flush_to(Ghost(upto.unwrap().index as int));   // [O4-3] LFlush: this node's log is durable up to `upto`\n"
         "            leader.progress.entries[index].data.inflight = Inflight::probe(None, upto.clone(), inflight_id);\n"
         "            proof { crate::ports::openraft::engine::Engine::lemma_after_flush(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), upto.unwrap().index as int); }   // [O4-3]\n", L_REC),
        ("            None => {\n                // the node does not exist anymore\n                return;\n",
         "            None => {\n                // the node does not exist anymore\n"
         "                proof { crate::ports::openraft::coupling::segment::lemma_prefix_refl(state.glog()); crate::ports::openraft::engine::Engine::lemma_after_flush(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), 0); }   // [O4-3] only the statistics moved\n"
         "                return;\n", L_REC),
        ('        state.io_state.cluster_committed.try_update(committed).ok();   // [O3, T3] a `&mut` accessor has no contract: the field is named\n',
         "        state.io_state.cluster_committed.try_update(committed).ok();   // [O3, T3] a `&mut` accessor has no contract: the field is named\n        proof {   // [O4-4 (d)] the leader's cluster commit is at its vote\n            reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);\n            assert(state.vote.data.committed && committed.committed_vote.leader_id == state.vote.data.leader_id);\n            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, true);\n            assert(<Option<crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec());\n            assert(old(state).cc_le()) by { reveal(crate::ports::openraft::raft_state::RaftState::wf); }\n            assert(state.cc_le());\n        }\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        sending_time: InstantOf,\n    ) {\n',
         '        sending_time: InstantOf,\n    )\n        requires old(leader).wf(),\n        ensures leader.progress == old(leader).progress, leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, *state == *old(state), *config == *old(config), *output == *old(output),   // [O4-7] only the clocks move\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        conflict: LogIdOf,\n        inflight_id: Option<InflightId>,\n    ) {\n',
         '        conflict: LogIdOf,\n        inflight_id: Option<InflightId>,\n    )\n        requires old(leader).wf(),\n        ensures leader.progress.same_values(old(leader).progress), leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, *state == *old(state), *config == *old(config), *output == *old(output),   // [O4-7] under K8 only the search bounds move\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        leader.progress.reset_at(index, prev_progress);\n    }\n',
         "        proof { crate::ports::openraft::shims::verus_glue::boundary_row(43, leader.progress.entries@[index as int].id == target && leader.progress.entries@[index as int].matching == prev_progress); }   // [O4-7, S row 43] with K8 (no log reversion) the updater keeps the entry's id and matching\n        let ghost mid_p = leader.progress;   // [O4-7]\n        leader.progress.reset_at(index, prev_progress);\n        proof {   // [O4-7] the values kept\n            assert(leader.progress.same_values(old(leader).progress)) by { broadcast use vstd::laws_cmp::group_laws_cmp; assert(crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&mid_p.entries@[index as int]) == prev_progress); }\n            crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress);\n        }\n    }\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), old(state).ack_ok(old(config).id, target, repl_res),   // [O4-3; K row 34]\n    {\n',
         '        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), old(state).ack_ok(old(config).id, target, repl_res),   // [O4-3; K row 34]\n        ensures crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(),   // [O4-7]\n    {\n        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-7]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('                Err(conflict) => {\n                    Self::update_conflicting(config, leader, state, output, target, conflict, inflight_id);\n                }\n',
         '                Err(conflict) => {\n                    proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); }\n                    Self::update_conflicting(config, leader, state, output, target, conflict, inflight_id);\n                    proof { crate::ports::openraft::engine::Engine::lemma_inv_leader_same(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output)); }   // [O4-7]\n                }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                if let Some(index) = leader.progress.index(&target) {\n                    leader.progress.entries[index].data.inflight = Inflight::None;\n                }\n',
         '                if let Some(index) = leader.progress.index(&target) {\n                    leader.progress.entries[index].data.inflight = Inflight::None;\n                    proof {   // [O4-7] the inflight data is no part of the invariant\n                        reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);\n                        assert(leader.progress.same_values(e0.leader.unwrap().progress)) by { assert(leader.progress.entries@[index as int].matching == e0.leader.unwrap().progress.entries@[index as int].matching); }\n                        crate::ports::openraft::coupling::quorum::lemma_inv_values(e0.leader.unwrap().progress, leader.progress);\n                        crate::ports::openraft::engine::Engine::lemma_inv_leader_same(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output));\n                    }\n                }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        // Thus, we just try again to purge when progress is updated.\n        Self::try_purge_log(config, leader, state, output);\n    }\n',
         '        // Thus, we just try again to purge when progress is updated.\n        let ghost e_p = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-5]\n        proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); reveal(RaftState::wf); }\n        Self::try_purge_log(config, leader, state, output);\n        proof { crate::ports::openraft::engine::Engine::lemma_inv_purge(e_p, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output)); }   // [O4-5] the purge is a view\n    }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('state.io_state == old(state).io_state, *config == *old(config),\n    {\n        crate::ports::openraft::shims::tracing::debug!(\n            "try_purge_log: last_purged_log_id: {}, purge_upto: {}",\n',
         'state.io_state == old(state).io_state, *config == *old(config),\n            *leader == *old(leader),\n            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> (state.log_ids == old(state).log_ids || (old(state).purge_upto matches Some(u) && crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, u))),   // [O4-5] a purge to the target, or nothing\n            *state == (RaftState { log_ids: state.log_ids, ..*old(state) }),\n    {\n        crate::ports::openraft::shims::tracing::debug!(\n            "try_purge_log: last_purged_log_id: {}, purge_upto: {}",\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, *state == *old(state),',
         'leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id, *state == *old(state),', 'O4 contract (the coupling invariant at an entry point: requires/ensures)', 2),
    ],
    ("openraft", "vote/raft_vote.rs"): [
        ("    fn is_same_leader(&self, leader_id: &LeaderCommitted<Self::LeaderId>) -> bool {\n",
         "    fn is_same_leader(&self, leader_id: &LeaderCommitted<Self::LeaderId>) -> (r: bool)\n"
         "        ensures crate::ports::openraft::shims::verus_glue::eq_is_structural::<LeaderCommitted<Self::LeaderId>>() ==> r == (<Self::LeaderId as crate::ports::openraft::vote::RaftLeaderId>::to_committed_spec(&self.leader_id_spec()) == *leader_id),   // [O4-3]\n"
         "    {\n", L_Q),
    ],
    ("openraft", "proposer/leader.rs"): [
        ("        self.progress.wf() && self.clock_progress.wf()\n    }\n",
         "        self.progress.wf() && self.clock_progress.wf()\n            && self.progress.inv()   // [O4-3] the replication progress's quorum invariant (O4-Q)\n    }\n", L_Q),
        ("        let progress = VecProgress::new(quorum_set.clone(), learner_ids.clone(), |id| {\n",
         f"        proof {{ {CP}quorum::lemma_vp_facts_log_id(); }}   // [O4-3]\n        let progress = VecProgress::new(quorum_set.clone(), learner_ids.clone(), |id| {{\n", L_Q),
        ("            r is None ==> count == 0 && *self == *old(self),\n",
         "            r is None ==> count == 0 && *self == *old(self),\n            r is Some ==> count > 0,   // [O4]\n", L_INV),
        ("        ensures r.transfer_to is None, r.committed_vote == vote, r.wf(),",
         "        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]\n            r.transfer_to is None, r.committed_vote == vote, r.wf(),", L_Q),
        ("        let progress = VecProgress::new(quorum_set.clone(), learner_ids.clone(), |id| {\n",
         "        let progress = VecProgress::new(quorum_set.clone(), learner_ids.clone(), |id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| -> (e: ProgressEntry) ensures e.id == id, e.matching is None {   // [O4-3, T3] the closure's contract: a fresh entry matches nothing\n", L_Q),
        ("        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]\n",
         "        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]\n"
         "            forall|j: int| 0 <= j < r.progress.voter_count ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-3] a new leader's voters match nothing\n", L_Q),
        ("        let mut clock_progress = VecProgress::new(quorum_set, learner_ids, IdVal::new_default);\n",
         "        proof {   // [O4-3] the fresh voters match nothing\n"
         "            broadcast use vstd::laws_cmp::group_laws_cmp;\n"
         "            assert(vstd::laws_cmp::obeys_cmp::<u64>());\n"
         "            assert forall|j: int| 0 <= j < progress.voter_count implies (#[trigger] progress.entries@[j]).matching is None by {}\n"
         "        }\n"
         "        let mut clock_progress = VecProgress::new(quorum_set, learner_ids, IdVal::new_default);\n", L_Q),
        ('        requires exists|i: int| 0 <= i < self.clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[i]) == *target,\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_instant();',
         '        requires exists|i: int| 0 <= i < self.clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[i]) == *target,\n        ensures self.progress == old(self).progress, self.committed_vote == old(self).committed_vote, self.last_log_id == old(self).last_log_id, self.transfer_to == old(self).transfer_to,\n            old(self).wf() ==> self.wf(),   // [O4-7] only the clock progress moves\n    {\n        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_instant();', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn mark_transfer(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) {\n',
         '    pub(crate) fn mark_transfer(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)\n        ensures *self == (Leader { transfer_to: Some(to), ..*old(self) }),   // [O4-7]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            r.transfer_to is None, r.committed_vote == vote, r.wf(), r.last_log_id == (match last_leader_log_ids { None => None, Some(l) => Some(crate::ports::openraft::log_id::LogId { leader_id: l.committed_leader_id, index: l.last }) }),\n    {\n',
         "            r.transfer_to is None, r.committed_vote == vote, r.wf(), r.last_log_id == (match last_leader_log_ids { None => None, Some(l) => Some(crate::ports::openraft::log_id::LogId { leader_id: l.committed_leader_id, index: l.last }) }),\n            // [O4-7] the blank entry: the vote's, the first of this leader's run, else past the last id\n            r.noop_log_id.leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id),\n            match last_leader_log_ids { None => r.noop_log_id.index == 0, Some(l) => if l.committed_leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id) { r.noop_log_id.index == l.first } else { r.noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(l.last) } },\n    {\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn noop_log_id(&self) -> &LogIdOf {\n',
         '    pub(crate) fn noop_log_id(&self) -> (r: &LogIdOf)\n        ensures *r == self.noop_log_id,   // [O4-7]\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('self.committed_vote == old(self).committed_vote, self.last_log_id == old(self).last_log_id, self.transfer_to == old(self).transfer_to,',
         'self.committed_vote == old(self).committed_vote, self.last_log_id == old(self).last_log_id, self.noop_log_id == old(self).noop_log_id, self.transfer_to == old(self).transfer_to,', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "raft/linearizable_read/read_log_id.rs"): [
        ('    pub(crate) fn new(noop_log_id: LogIdOf, committed: Option<LogIdOf>) -> Self\n',
         '    pub(crate) fn new(noop_log_id: LogIdOf, committed: Option<LogIdOf>) -> (r: Self)\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    {\n        proof { if let Some(c) = committed { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(c, noop_log_id); } }\n',
         "        ensures r.log_id == crate::ports::openraft::coupling::read::read_lid(noop_log_id, committed),   // [O4-7] the larger of the blank entry's and the committed id\n    {\n        proof { if let Some(c) = committed { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(c, noop_log_id); crate::ports::openraft::shims::verus_glue::lemma_log_id_order(noop_log_id, c); } }\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "engine/handler/leader_handler/mod.rs"): [
        ("    pub(crate) fn leader_append_entries(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, payloads: Vec<PayloadOf>) -> Option<LeaderLogIds<CommittedLeaderIdOf>>\n",
         "    pub(crate) fn leader_append_entries(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, payloads: Vec<PayloadOf>) -> (r: Option<LeaderLogIds<CommittedLeaderIdOf>>)\n", L_INV),
        ("        ensures state.vote == old(state).vote, *config == *old(config), state.wf(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote == old(leader).committed_vote, leader.wf(), leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, state.io_state.apply_progress == old(state).io_state.apply_progress\n",
         "        ensures state.vote == old(state).vote, *config == *old(config), state.wf(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote == old(leader).committed_vote, leader.wf(), leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, state.io_state.apply_progress == old(state).io_state.apply_progress,\n"
         "            // [O4] what was appended: the held indices keep their leaders, the batch's indices are the leader's\n"
         "            r is None ==> payloads.len() == 0 && *state == *old(state),\n"
         "            r is Some ==> payloads.len() > 0,\n"
         "            leader.progress.same_values(old(leader).progress),   // [O4-3] the static gate: no membership entry rebuilds the progress\n"
         "            (old(state).log_ids.last_spec() is Some && r is Some) ==> (state.log_ids.purged == old(state).log_ids.purged\n"
         "                && state.log_ids.last_index_view() == old(state).log_ids.last_index_view() + payloads.len()\n"
         "                && state.log_ids.keeps_leaders(old(state).log_ids)\n"
         "                && state.log_ids.at_view(0) == old(state).log_ids.at_view(0)   // [O4-4]\n"
         "                && state.log_ids.new_range_at(old(state).log_ids.last_index_view(), state.log_ids.last_index_view(), leader.committed_vote.leader_id)\n"
         "                && state.log_ids.last_spec() is Some && state.log_ids.last_spec().unwrap().leader_id == leader.committed_vote.leader_id),\n", L_INV),
        ("        if let Some((log_id, m)) = membership_entry {\n",
         "        if let Some((log_id, m)) = membership_entry {\n            proof { crate::ports::openraft::shims::verus_glue::boundary_row(33, false); }   // [O4, boundary row 33] static voters: a client batch holds no membership entry (outside the gate)\n", L_Q),
        ('            leader.progress.same_values(old(leader).progress),   // [O4-3] the static gate: no membership entry rebuilds the progress\n',
         '            leader.progress.same_values(old(leader).progress),   // [O4-3] the static gate: no membership entry rebuilds the progress\n            state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4 (d)]\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('            state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4 (d)]\n',
         "            state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4 (d)]\n            r is Some ==> state.io_state.log_progress.accepted == (if <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: leader.committed_vote, log_id: state.log_ids.last_spec() })), &old(state).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: leader.committed_vote, log_id: state.log_ids.last_spec() })) } else { old(state).io_state.log_progress.accepted }),   // [O4-4 (d)] the leader's io names its new last log id\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn transfer_leader(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) {\n',
         '    pub(crate) fn transfer_leader(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)\n        ensures leader.progress == old(leader).progress, leader.last_log_id == old(leader).last_log_id, leader.committed_vote == old(leader).committed_vote,\n            old(leader).wf() ==> leader.wf(), *config == *old(config),\n            *state == (RaftState { vote: state.vote, ..*old(state) }), state.vote.data == old(state).vote.data,   // [O4-7] the target and the lease only\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('output: &mut EngineOutput) -> ReadLogId\n        requires match state.io_state',
         'output: &mut EngineOutput) -> (r: ReadLogId)\n        requires match state.io_state', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('*output == *old(output),\n    {\n        ReadLogId::new(leader.noop_log_id.clone(), state.local_committed().cloned())\n',
         '*output == *old(output),\n            r.log_id == crate::ports::openraft::coupling::read::read_lid(leader.noop_log_id, state.io_state.apply_progress.accepted),   // [O4-7]\n    {\n        ReadLogId::new(leader.noop_log_id.clone(), state.local_committed().cloned())\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('leader.progress == old(leader).progress, leader.last_log_id == old(leader).last_log_id,',
         'leader.progress == old(leader).progress, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id,', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
    ],
    ("openraft", "engine/engine_output.rs"): [
        ("    pub(crate) fn push_command(&mut self, cmd: Command) {\n",
         "    pub(crate) fn push_command(&mut self, cmd: Command)\n        ensures self.commands@ == old(self).commands@.push(cmd), self.pending_responds == old(self).pending_responds,\n    {\n", L_INV),
        ("    pub(crate) fn prepend_command(&mut self, cmd: Command) {\n",
         "    pub(crate) fn prepend_command(&mut self, cmd: Command)\n        ensures self.commands@ == seq![cmd] + old(self).commands@, self.pending_responds == old(self).pending_responds,\n    {\n", L_INV),
        ("    pub(crate) fn pop_command(&mut self) -> Option<Command> {\n",
         "    pub(crate) fn pop_command(&mut self) -> (r: Option<Command>)\n"
         "        ensures self.pending_responds == old(self).pending_responds,\n"
         "            match r { Some(c) => old(self).commands@.len() > 0 && c == old(self).commands@[0] && self.commands@ == old(self).commands@.subrange(1, old(self).commands@.len() as int), None => self.commands@ == old(self).commands@ },\n"
         "    {\n", L_INV),
    ],
    ("openraft-lift", "core/protocol.rs"): [
        # [O4-3] the membership writes reach the client write unchanged (static gate: a membership entry views as a value)
        ("        requires self.engine.wf(), self.engine.state.has_room(), (*self.engine.state.membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration\n",
         "        requires self.engine.inv(), self.engine.state.has_room(), (*self.engine.state.membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration\n        ensures self.engine.inv(),\n", L_INV),
        ("        requires self.engine.wf(), self.engine.state.has_room(), payload is Membership,   // [K row] the caller bound a membership into the payload (`RaftPayload::with_membership`)\n",
         "        requires self.engine.inv(), self.engine.state.has_room(), payload is Membership,   // [K row] the caller bound a membership into the payload (`RaftPayload::with_membership`)\n        ensures self.engine.inv(),\n", L_INV),
        # [O4-3] the client write: one LClientRequest per entry
        ("        requires self.engine.wf(), self.engine.state.has_room(), payloads.len() == responders.len(),",
         "        requires self.engine.inv(), self.engine.state.has_room(), payloads.len() == responders.len(),", L_INV),
        ("   // [K row] the batch fits below u64::MAX   // [K row] one responder per payload (the original's `debug_assert_eq`)\n    {\n",
         "   // [K row] the batch fits below u64::MAX   // [K row] one responder per payload (the original's `debug_assert_eq`)\n        ensures self.engine.inv(),\n    {\n", L_INV),
        ("                return None;\n        }\n        let mut lh = LeaderHandler {\n",
         "                return None;\n        }\n        let ghost pre = self.engine;   // [O4]\n        let ghost ps = payloads@;   // [O4]\n        let mut lh = LeaderHandler {\n", L_REC),
        ("        let log_ids = LeaderHandler::leader_append_entries(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, payloads)?;\n",
         "        let log_ids = match LeaderHandler::leader_append_entries(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, payloads) {   // [O4, T3] `?` written out: the early return carries a proof\n"
         "            Some(x) => x,\n"
         "            None => {\n"
         "                proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); Engine::lemma_wire_ok_frame(pre, self.engine); }   // [O4] nothing appended: the view is unchanged\n"
         "                return None;\n"
         "            }\n"
         "        };\n"
         "        // [O4] (ghost) the batch: one LClientRequest per entry\n"
         f"        let ghost es = {CP}leader::batch_entries(crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).current_term, ps);\n"
         "        proof {\n"
         "            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);\n"
         "            assert(pre.alpha().role is Leader);\n"
         "        }\n"
         "        let ghost mid = self.engine;\n"
         "        self.engine.state.record_client_requests(Ghost(es));\n"
         "        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.engine.state.universe(), self.engine.config.id); }\n"
         "        self.engine.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)\n"
         "        proof { Engine::lemma_wf_ghost_only(&mid, &self.engine); pre.lemma_append_coupled(self.engine, es); }\n", L_REC),
        ("                        self.engine.handle_pre_vote_resp(target, resp);\n",
         f"                        proof {{ {G}boundary_row(32, self.engine.vote_resp_ok(target, resp)); }}   // [O4, K row 32] the host hands in a well-formed reply\n"
         + "                        self.engine.handle_pre_vote_resp(target, resp);\n", L_PEND),
        ("                        self.engine.handle_vote_resp(target, resp);\n",
         f"                        proof {{ {G}boundary_row(32, self.engine.vote_resp_ok(target, resp)); }}   // [O4, K row 32] the host hands in a well-formed vote response\n"
         + "                        self.engine.handle_vote_resp(target, resp);\n", L_PEND),
        # [O4-3] the leader's replication progress and its own flush reach the commit rule
        ("                crate::ports::openraft::shims::tracing::debug!(\"recv Notification::ReplicationProgress: progress: {}\", progress);\n\n                if self.engine.leader.is_some() {\n",
         "                crate::ports::openraft::shims::tracing::debug!(\"recv Notification::ReplicationProgress: progress: {}\", progress);\n\n                if self.engine.leader.is_some() {\n"
         "                    proof { self.engine.lemma_inv_of_leader(); }   // [O4-7] the entry point's invariant\n"
         "                    proof { crate::ports::openraft::shims::verus_glue::boundary_row(34, self.engine.state.ack_ok(self.engine.config.id, progress.target, progress.result)); }   // [O4-3, K row 34] a progress from another node of the universe; a success names a log id this leader sent\n", L_PEND),
        ("                    if Self::does_vote_match(\"Leader\", &log_io_id.committed_vote, my_vote, \"LocalIO Notification\") {\n",
         "                    if Self::does_vote_match(\"Leader\", &log_io_id.committed_vote, my_vote, \"LocalIO Notification\") {\n"
         "                        proof { self.engine.lemma_inv_of_leader(); }   // [O4-7] the entry point's invariant\n"
         "                        proof { crate::ports::openraft::shims::verus_glue::boundary_row(35, match log_io_id.log_id { Some(m) => self.engine.state.lid_in(m), None => true }); }   // [O4-3, K row 35] a flushed log io of this leader names a log id of its log\n", L_PEND),
        # [O4-4] the AppendEntries request: K row 36, pending row 8
        ("        requires self.engine.wf(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n",
         "        requires self.engine.wf(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n            self.engine.ae_req_ok(req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }),   // [O4-4, K row 36] a well-formed request (coupling.md §10)\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        self.engine.handle_append_entries(&req.vote, segment, tx);\n',
         '        self.engine.handle_append_entries(&req.vote, segment, tx);\n', 'O4 pending row (the invariant trusted at a call from code not instrumented yet; coupling.md §9)'),
        # [O4-4 (d)] the leader's accepted io
        ('        proof { Engine::lemma_wf_ghost_only(&mid, &self.engine); pre.lemma_append_coupled(self.engine, es); }\n',
         "        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); crate::ports::openraft::coupling::leader::lemma_leader_io_append(pre.state, self.engine.state, pre.state.vote.data.leader_id); }   // [O4-4 (d)] the leader's io after the append\n        proof { Engine::lemma_wf_ghost_only(&mid, &self.engine); pre.lemma_append_coupled(self.engine, es); }\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        # [O4-4 (d)] the follower's commit at the carrier
        ('        let committed = LogIOId::new(req.vote.to_committed(), req.leader_commit);\n        self.engine.state.update_committed(committed);\n',
         "        let ghost pre_c = self.engine;   // [O4-4 (d)]\n        proof { crate::ports::openraft::shims::verus_glue::boundary_row(39, self.engine.commit_row_ok(req.vote, req.leader_commit)); }   // [O4-4 (d), B row 39] the request's commit lies in one log with the accepted id; so does a leader's cluster commit\n        let committed = LogIOId::new(req.vote.to_committed(), req.leader_commit);\n        self.engine.state.update_committed(committed);\n        self.engine.ghost_learn_commit(Ghost(pre_c), Ghost(req.vote), Ghost(req.leader_commit));   // [O4-4 (d)] LLearnCommit when the commit moves (coupling.md §2.9)\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ("    pub(super) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx)\n        requires self.engine.wf(), self.engine.state.has_room(), match self.engine.leader { None => true, Some(l) => match self.engine.state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &(*l).noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == (*l).noop_log_id.leader_id } },   // [B row] a committed entry beyond the leader's noop id is the leader's own (the read index is sound)\n",
         "    pub(super) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx)\n        requires self.engine.inv(), self.engine.state.has_room(),\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool\n        requires self.engine.wf(), self.engine.state.has_room(),   // [O3 contract]\n',
         '    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool\n        requires self.engine.inv(), self.engine.state.has_room(),   // [O3 contract]\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn process_pending_reads(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(),\n',
         '    fn process_pending_reads(&mut self)\n        requires self.engine.inv(), self.engine.state.has_room(),\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn fail_pending_reads(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(),\n',
         '    fn fail_pending_reads(&mut self)\n        requires self.engine.inv(), self.engine.state.has_room(),\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ("    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx)\n        requires self.engine.wf(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n            self.engine.ae_req_ok(req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }),   // [O4-4, K row 36] a well-formed request (coupling.md §10)\n",
         "    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx)\n        requires self.engine.inv(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n            self.engine.ae_req_ok(req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }),   // [O4-4, K row 36] a well-formed request (coupling.md §10)\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal>\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n',
         '    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal>\n        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn handle_local_io(&mut self, io_id: IOId)\n        requires self.engine.wf(), self.engine.state.has_room(),\n',
         '    fn handle_local_io(&mut self, io_id: IOId)\n        requires self.engine.inv(), self.engine.state.has_room(),\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn handle_state_machine_result(&mut self, command_result: sm::CommandResult) -> Result<(), Fatal>\n        requires self.engine.wf(), self.engine.state.has_room(),\n',
         '    fn handle_state_machine_result(&mut self, command_result: sm::CommandResult) -> Result<(), Fatal>\n        requires self.engine.inv(), self.engine.state.has_room(),\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn handle_tick(&mut self, i: u64)\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n',
         '    fn handle_tick(&mut self, i: u64)\n        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n        ensures self.engine.inv(),   // [O4-7] the carrier keeps the invariant\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('    fn handle_tick_election(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n        ensures self.engine.wf(), self.engine.state.has_room(),\n',
         '    fn handle_tick_election(&mut self)\n        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n        ensures self.engine.inv(), self.engine.state.has_room(),\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        if self.engine.try_leader_handler().is_err() {\n            crate::ports::openraft::shims::tracing::debug!(\n                "{} failed to send heartbeat, not a Leader: now: {}",',
         '        let ghost pre = self.engine;   // [O4-7]\n        if self.engine.try_leader_handler().is_err() {\n            crate::ports::openraft::shims::tracing::debug!(\n                "{} failed to send heartbeat, not a Leader: now: {}",', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        if lh.leader.get_transfer_to().is_some() {\n            crate::ports::openraft::shims::tracing::debug!(\n                "{} is transferring leadership, skip sending heartbeat: now: {}",\n                emitter,\n                crate::ports::openraft::shims::verus_glue::now().display()\n            );\n            return false;\n        }\n',
         '        // [O4-7, T3] the transfer check reads the leader before the handler borrow (Verus loses the Engine\'s fields\n        // when a struct of `&mut` borrows ends without a call)\n        if (match self.engine.leader.as_ref() { Some(l) => l.get_transfer_to().is_some(), None => false }) {\n            crate::ports::openraft::shims::tracing::debug!(\n                "{} is transferring leadership, skip sending heartbeat: now: {}",\n                emitter,\n                crate::ports::openraft::shims::verus_glue::now().display()\n            );\n            return false;\n        }\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n', 'T3 (equivalent rewrite for the O4 proofs: a read through a `&mut` handle becomes a shared borrow)'),
        ('        if !LeaderHandler::send_heartbeat(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, false) {\n            return false;\n        }\n',
         '        if !LeaderHandler::send_heartbeat(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, false) {\n            proof { Engine::lemma_inv_out(pre, self.engine); }   // [O4-7] heartbeats are recorded eagerly (§2.7)\n            return false;\n        }\n        proof { Engine::lemma_inv_out(pre, self.engine); }   // [O4-7]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                let lh = LeaderHandler {\n                    config: &mut self.engine.config,\n                    leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n                    state: &mut self.engine.state,\n                    output: &mut self.engine.output,\n                };\n                // Quorum satisfaction takes precedence over a delayed timeout wake-up.\n                let quorum_acked_at = lh.leader.last_quorum_acked_time();\n',
         '                // [O4-7, T3] the leader is only read: a shared borrow, not the handler (Verus loses the Engine\'s fields when a\n                // struct of `&mut` borrows ends without a call)\n                let lh_leader = match self.engine.leader.as_ref() { Some(x) => &**x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } };\n                // Quorum satisfaction takes precedence over a delayed timeout wake-up.\n                let quorum_acked_at = lh_leader.last_quorum_acked_time();\n', 'T3 (equivalent rewrite for the O4 proofs: a read through a `&mut` handle becomes a shared borrow)'),
        ('                let leader = &*lh.leader;\n',
         '                let leader = lh_leader;   // [O4-7, T3]\n', 'T3 (equivalent rewrite for the O4 proofs: a read through a `&mut` handle becomes a shared borrow)'),
        ('        self.engine.state.io_state.log_progress.try_flush(io_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named\n\n        match io_id {',
         '        let ghost pre = self.engine;   // [O4-7]\n        self.engine.state.io_state.log_progress.try_flush(io_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named\n        proof { Engine::lemma_inv_io_flush(pre, self.engine); }   // [O4-7] the flushed io is no part of the invariant\n\n        match io_id {', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                        { let mut rh = ReplicationHandler { config: &mut self.engine.config, leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }, state: &mut self.engine.state, output: &mut self.engine.output }; ReplicationHandler::update_local_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, log_io_id.log_id); }\n',
         '                        { let mut rh = ReplicationHandler { config: &mut self.engine.config, leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }, state: &mut self.engine.state, output: &mut self.engine.output }; ReplicationHandler::update_local_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, log_io_id.log_id); }\n                        proof { self.engine.lemma_inv_from_leader(self.engine.config, *self.engine.leader.unwrap(), self.engine.state, self.engine.output); }   // [O4-7]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                self.engine.on_building_snapshot_done(meta);\n',
         '                proof { crate::ports::openraft::shims::verus_glue::boundary_row(46, crate::ports::openraft::coupling::purge::built_snap_ok(self.engine.state, meta)); }   // [O4-5, K row 46] a built snapshot holds applied entries\n                self.engine.on_building_snapshot_done(meta);\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                self.engine.state.io_state.log_progress.try_flush(IOId::Log(log_io_id));   // [O3, T3] a `&mut` accessor has no contract: the field is named\n',
         '                let ghost pre = self.engine;   // [O4-7]\n                self.engine.state.io_state.log_progress.try_flush(IOId::Log(log_io_id));   // [O3, T3] a `&mut` accessor has no contract: the field is named\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                        st.snapshot.try_flush(last.clone());\n                    }\n                }\n',
         '                        st.snapshot.try_flush(last.clone());\n                    }\n                }\n                proof { Engine::lemma_inv_io_flush(pre, self.engine); }   // [O4-7]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                self.engine.state.io_state.apply_progress.try_flush(res.last_applied);   // [O3, T3] a `&mut` accessor has no contract: the field is named\n',
         '                let ghost pre = self.engine;   // [O4-7]\n                self.engine.state.io_state.apply_progress.try_flush(res.last_applied);   // [O3, T3] a `&mut` accessor has no contract: the field is named\n                proof { Engine::lemma_inv_io_flush(pre, self.engine); }   // [O4-7] the applied io is no part of the invariant\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('            if let Some(l) = self.engine.leader_mut() {\n',
         '            let ghost pre = self.engine;   // [O4-7]\n            if let Some(l) = self.engine.leader.as_mut() {   // [O4-7, T3] a `&mut` accessor has no contract: the field is named\n', 'T3 (equivalent rewrite for the O4 proofs: a read through a `&mut` handle becomes a shared borrow)'),
        ('heartbeat_interval(self.config.as_ref())));\n            }\n        }\n',
         'heartbeat_interval(self.config.as_ref())));\n                proof { reveal(Engine::wf); reveal(Engine::leader_wf); crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress); Engine::lemma_inv_leader_same(pre, self.engine); }   // [O4-7] a timer is no part of the invariant\n            }\n        }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                    VoteHandler::update_vote(&mut self.engine.config, &mut self.engine.state, &mut self.engine.output, &mut self.engine.leader, &mut self.engine.candidate, &mut self.engine.pre_candidate, &higher).ok();\n',
         "                    proof { crate::ports::openraft::shims::verus_glue::boundary_row(44, self.engine.higher_vote_ok(target, higher)); }   // [O4-7, K row 44] a refusal's higher vote: greater than this leader's, naming another node\n                    let ghost pre = self.engine;   // [O4-7]\n                    VoteHandler::update_vote(&mut self.engine.config, &mut self.engine.state, &mut self.engine.output, &mut self.engine.leader, &mut self.engine.candidate, &mut self.engine.pre_candidate, &higher).ok();\n                    proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }\n                    self.engine.ghost_higher_vote(Ghost(pre), Ghost(target), Ghost(higher));   // [O4-7] LStepDown on the refusal\n", 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                    ReplicationHandler::update_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, progress.target, stream_id, progress.result, inflight_id);\n',
         '                    ReplicationHandler::update_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, progress.target, stream_id, progress.result, inflight_id);\n                    proof { self.engine.lemma_inv_from_leader(self.engine.config, *self.engine.leader.unwrap(), self.engine.state, self.engine.output); }   // [O4-7]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('            } => {\n                if self.engine.leader.is_some() {\n                    let mut rh = ReplicationHandler {\n',
         '            } => {\n                if self.engine.leader.is_some() {\n                    let ghost pre = self.engine;   // [O4-7]\n                    proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n                    let mut rh = ReplicationHandler {\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('                    ReplicationHandler::try_update_leader_clock(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, stream_id, target, sending_time);\n',
         '                    ReplicationHandler::try_update_leader_clock(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, stream_id, target, sending_time);\n                    proof { crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress); Engine::lemma_inv_leader_same(pre, self.engine); }   // [O4-7] only the clocks move\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    fn does_vote_match<V, W>(role: &str, sent_vote: &V, my_vote: Option<&W>, msg: &str) -> bool\n    where\n        V: RaftVote,\n        W: RaftVote<LeaderId = V::LeaderId>,\n    {\n',
         '    fn does_vote_match<V, W>(role: &str, sent_vote: &V, my_vote: Option<&W>, msg: &str) -> (r: bool)\n    where\n        V: RaftVote,\n        W: RaftVote<LeaderId = V::LeaderId>,\n        ensures r ==> my_vote is Some,   // [O4-7] a match needs a vote in the role\n    {\n', 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('                return;\n        }\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        let read_log_id = LeaderHandler::get_read_log_id(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output);\n',
         '                return;\n        }\n        proof { self.engine.lemma_committed_above_noop(); }   // [O4-7] the read log id is this leadership\'s (proved; a boundary row before)\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        let read_log_id = LeaderHandler::get_read_log_id(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output);\n        let ghost rl = read_log_id.log_id;   // [O4-7]\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        if lh.leader.is_self_quorum() {\n            tx.send(Ok(linearizer)).ok();\n            return;\n        }\n',
         '        if lh.leader.is_self_quorum() {\n            tx.send(Ok(linearizer)).ok();\n            proof { self.engine.lemma_read_index(); }\n            self.engine.ghost_read_request(Ghost(rl.index as int));   // [O4-7] LReadRequest (its answer: R4)\n            return;\n        }\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        (')) {\n            tx.send(Ok(linearizer)).ok();\n            return;\n        }\n\n        let min_quorum_acked_at',
         ')) {\n            proof { crate::ports::openraft::shims::verus_glue::boundary_row(48, false); }   // [O4-7, K row 48] ReadIndex (age 0) and a monotone clock: no acknowledgement the leader recorded lies after `now`, so this lease path is not taken (outside the gate)\n            tx.send(Ok(linearizer)).ok();\n            return;\n        }\n\n        let min_quorum_acked_at', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('        self.pending_reads.push(min_quorum_acked_at, pending_read);\n',
         '        self.pending_reads.push(min_quorum_acked_at, pending_read);\n        proof { self.engine.lemma_read_index(); }\n        self.engine.ghost_read_request(Ghost(rl.index as int));   // [O4-7] LReadRequest\n', 'O4 recording (ghost-op calls and their proof blocks)'),
        ('    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx)\n',
         "    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx, Ghost(x): Ghost<int>)   // [O4-7] the request's read context (ghost, from the host: K row 36)\n", 'O4 contract (the coupling invariant at an entry point: requires/ensures)'),
        ('        self.engine.ghost_learn_commit(Ghost(pre_c), Ghost(req.vote), Ghost(req.leader_commit));   // [O4-4 (d)] LLearnCommit when the commit moves (coupling.md §2.9)\n',
         "        self.engine.ghost_learn_commit(Ghost(pre_c), Ghost(req.vote), Ghost(req.leader_commit));   // [O4-4 (d)] LLearnCommit when the commit moves (coupling.md §2.9)\n        self.engine.ghost_ae_echo(Ghost(req.vote), Ghost(x));   // [O4-7] the echo of the request's read context (coupling.md §2.11)\n", 'O4 recording (ghost-op calls and their proof blocks)'),
    ],
}

# Functions that record (they change the ghost state): no frame. Keyed by file, the function names.
GS_SKIP = {
    ("openraft", "engine/engine_impl.rs"): {"elect", "elect_by_leadership_transfer", "do_elect", "pre_elect", "handle_pre_vote_resp", "handle_pre_vote_req", "handle_vote_req", "handle_vote_resp", "establish_leader", "append_entries", "handle_append_entries", "startup", "handle_install_full_snapshot"},
    ("openraft", "engine/handler/replication_handler/mod.rs"): {"update_matching", "try_commit_quorum_accepted", "update_progress", "update_local_progress"},
}

# [O4-5] The functions that write the snapshot's metadata or the purge target: no snapshot frame.
SNAP_SKIP = {"update_purge_upto", "schedule_policy_based_purge", "update_snapshot", "install_full_snapshot",
             "on_building_snapshot_done", "trigger_purge_log", "handle_install_full_snapshot"}

FN_HEAD = re.compile(r"^(\s*)(pub(\([^)]*\))?\s+)?(const\s+)?fn\s+(\w+)")
IMPL_HEAD = re.compile(r"^impl\b(.*)$")


def _strip_comment(line):
    k = line.find("//")
    return line if k < 0 else line[:k]


def gs_frames(out, key, counts):
    """Adds the ghost frame to every exec function of a `verus!` file that can change a `RaftState`: a
    `&mut RaftState` parameter, or `&mut self` in an inherent impl of `RaftState` or `Engine`."""
    if not any(l.startswith("verus! {") for l in out):
        return out
    skip = GS_SKIP.get(key, set())
    res = []
    impl = None
    i = 0
    n = len(out)
    while i < n:
        line = out[i]
        m = IMPL_HEAD.match(line)
        if m:
            rest = m.group(1)
            impl = None
            if " for " not in rest:
                if re.search(r"\bRaftState\b", rest):
                    impl = "RaftState"
                elif re.search(r"\bEngine\b", rest):
                    impl = "Engine"
        elif line.startswith("}"):
            impl = None
        fm = FN_HEAD.match(line)
        if not fm or fm.group(5) in skip:
            res.append(line); i += 1; continue
        attrs = "\n".join(res[-3:])
        if "#[verifier::external]" in attrs or "#[test]" in attrs:
            res.append(line); i += 1; continue
        indent = fm.group(1)
        # the parameter list: from the first `(` to its match
        j = i; depth = 0; started = False; params = ""; end_line = None
        while j < n:
            t = _strip_comment(out[j])
            if j == i:
                t = " " * fm.end() + t[fm.end():]   # after the name (`pub(crate)` has parentheses too)
            for ch_i, ch in enumerate(t):
                if ch == "(":
                    depth += 1; started = True
                elif ch == ")":
                    depth -= 1
                if started:
                    params += ch
                if started and depth == 0:
                    end_line = j; break
            if end_line is not None:
                break
            params += "\n"; j += 1
        frames = []
        snap = fm.group(5) not in SNAP_SKIP
        pm = re.search(r"\b(\w+): &mut RaftState\b", params)
        if pm:
            v = pm.group(1)
            frames.append(f"{v}.gs == old({v}).gs")
            if snap:
                frames.append(f"{v}.snapshot_meta == old({v}).snapshot_meta, {v}.purge_upto == old({v}).purge_upto")
        elif "&mut self" in params and impl == "RaftState":
            frames.append("self.gs == old(self).gs")
            if snap:
                frames.append("self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto")
        elif "&mut self" in params and impl == "Engine":
            frames.append("self.state.gs == old(self).state.gs")
            if snap:
                frames.append("self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto")
            frames.append(f"{CP}view::out_frame(old(self).output, self.output)")
        om = re.search(r"\b(\w+): &mut EngineOutput\b", params)
        if om:
            v = om.group(1)
            frames.append(f"{CP}view::out_frame(*old({v}), *{v})")
        frame = ", ".join(frames) if frames else None
        # the return type: a function that returns a borrow of the state (a handler handle) carries no contract on it
        ret = _strip_comment(out[end_line])[_strip_comment(out[end_line]).rfind(")") + 1:] if end_line == i else _strip_comment(out[end_line])
        if frame is not None and ("'_" in ret or "&mut" in ret or "Handler" in ret):
            frame = None
        if frame is None:
            res.append(line); i += 1; continue
        # the header: up to the body's `{`
        k = end_line
        if _strip_comment(out[k]).rstrip().endswith("{"):
            body = out[k]
            pos = _strip_comment(body).rstrip().rfind("{")
            head_lines = out[i:k] + [body[:pos].rstrip(), f"{indent}    ensures {frame},", f"{indent}{body[pos:]}"]
            res.extend(head_lines); i = k + 1
            counts[L_FRAME] = counts.get(L_FRAME, 0) + 1
            continue
        b = k + 1
        while b < n and not (out[b].startswith(indent + "{") and out[b][len(indent):len(indent) + 1] == "{"):
            b += 1
        assert b < n, (key, fm.group(5))
        head = out[i:b]
        done = False
        for h in range(len(head)):
            em = re.match(r"^(\s*)ensures\b\s*(.*)$", head[h])
            if em and h > end_line - i:
                rest = em.group(2)
                head[h] = f"{em.group(1)}ensures {frame}," + (f" {rest}" if rest else "")
                done = True; break
        if not done:
            head.append(f"{indent}    ensures {frame},")
        res.extend(head); i = b
        counts[L_FRAME] = counts.get(L_FRAME, 0) + 1
        i = _loop_frames(out, i, indent, frame, res, counts)
    return res


def _loop_frames(out, i, indent, frame, res, counts):
    """Copies the body of the function starting at line `i` (its `{`) into `res`, adding the frame to every loop
    invariant (a loop that changes the state must keep the ghost state too)."""
    n = len(out)
    while i < n:
        line = out[i]
        res.append(line)
        if line == indent + "}":
            return i + 1
        im = re.match(r"^(\s*)invariant\b\s*(.*)$", line)
        if im:
            rest = im.group(2)
            res[-1] = f"{im.group(1)}invariant {frame}," + (f" {rest}" if rest else "")
            counts[L_FRAME] = counts.get(L_FRAME, 0) + 1
        i += 1
    return i



def apply(out, key, counts):
    """Applies the O4 entries of `key` to the lines `out` (exact text; the count must match), then the ghost frames."""
    if key[0] == "openraft":
        out = _apply_table(out, key, counts)
        return gs_frames(out, key, counts)
    return _apply_table(out, key, counts)


def _apply_table(out, key, counts):
    if key not in O4:
        return out
    text = "\n".join(out)
    for entry in O4[key]:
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
