# [O2 step 5] The lifted carrier `core/protocol.rs` inside `verus!`. Its host-typed fields (the read queue,
# the responder queue, the runtime flags, the stats recorders) are opaque external types with their
# operations trusted in `shims/verus_glue.rs` (T11); the rewrites below are the carrier's Verus-rejected
# syntax (T3/T4/T9/T11), applied to the lifted text after `wrap_verus`. Exact-text entries: (old, new,
# label[, count]); a mismatch aborts the seed with the context.
G = "crate::ports::openraft::shims::verus_glue::"
T3 = "T3 (equivalent rewrite: iterator/closure/Option form)"
T4 = "T4 monomorphization (lines)"
T9 = "T9 (dead code: `runtime-stats` feature, not defined in this crate)"
T11 = "T11 (host operation through a glue function)"

TO4 = "TO4 (handle built at the use site: a returned `&mut` handle carries no contract)"
U = 'crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader")'
L_O3 = "O3 contract (spec fn / requires / ensures: a pure addition)"
ENG_WF = "        requires self.engine.wf(), self.engine.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n"
CARRIER = {
    ("openraft", "core/raft_core.rs"): [
        ("    payloads: MembershipPayloads,\n) -> Result<<C as crate::ports::openraft::RaftTypeConfig>::Payload, ChangeMembershipErrorOf>\n{\n", "    payloads: MembershipPayloads,\n) -> Result<<C as crate::ports::openraft::RaftTypeConfig>::Payload, ChangeMembershipErrorOf>\n    requires (*membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration\n{\n", L_O3),
        ('        let mut lh = match self.ensure_leader_handler() {\n            Ok(leading_handler) => leading_handler,\n            Err(forward) => {\n', '        if let Err(forward) = self.ensure_leader_handler() {\n', TO4),
        ('                return;\n            }\n        };\n\n        let read_log_id = lh.get_read_log_id();\n', '                return;\n        }\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        let read_log_id = lh.get_read_log_id();\n', TO4),
        ('        let lh = match self.ensure_writable_leader_handler() {\n            Ok(lh) => lh,\n            Err(forward) => {\n', '        if let Err(forward) = self.ensure_writable_leader_handler() {\n', TO4),
        ('                return;\n            }\n        };\n\n        // Read the barrier while the leader handler is still borrowed', '                return;\n        }\n\n        // Read the barrier while the leader handler is still borrowed', TO4),
        ('        let mut lh = match self.ensure_writable_leader_handler() {\n            Ok(lh) => lh,\n            Err(forward_err) => {\n', '        if let Err(forward_err) = self.ensure_writable_leader_handler() {\n', TO4),
        ('                return None;\n            }\n        };\n\n        let entry_count = payloads.len() as u64;\n', '                return None;\n        }\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        let entry_count = payloads.len() as u64;\n', TO4),
        ('        let Some(mut lh) = self.engine.try_leader_handler().ok() else {\n', '        if self.engine.try_leader_handler().is_err() {\n', TO4),
        ('            return false;\n        };\n\n        if lh.leader.get_transfer_to().is_some() {\n', '            return false;\n        }\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        if lh.leader.get_transfer_to().is_some() {\n', TO4),
        ('        let lh_res = self.engine.try_leader_handler();\n        match lh_res {\n            Ok(lh) => {\n', '        let lh_res = self.engine.try_leader_handler();\n        match lh_res {\n            Ok(()) => {\n                let lh = LeaderHandler {\n                    config: &mut self.engine.config,\n                    leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n                    state: &mut self.engine.state,\n                    output: &mut self.engine.output,\n                };\n', TO4),
        ('        let lh = self.engine.try_leader_handler()?;\n\n        // If the leader is transferring leadership, forward requests to the new leader.\n        if let Some(to) = lh.leader.get_transfer_to() {\n            let forward = lh.state.new_forward_to_leader(to.clone());\n            return Err(forward.with_reason(ForwardReason::LeadershipTransfer));\n        }\n\n        Ok(lh)\n', '        self.engine.try_leader_handler()?;\n        let leader = match self.engine.leader.as_ref() { Some(x) => x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } };\n\n        // If the leader is transferring leadership, forward requests to the new leader.\n        if let Some(to) = leader.get_transfer_to() {\n            let forward = self.engine.state.new_forward_to_leader(to.clone());\n            return Err(forward.with_reason(ForwardReason::LeadershipTransfer));\n        }\n\n        Ok(())\n', TO4),
        ('        let lh = self.ensure_leader_handler()?;\n\n        if !lh.is_lease_valid() {\n            return Err(ForwardToLeader::empty().with_reason(ForwardReason::LeaseExpired));\n        }\n\n        Ok(lh)\n', '        self.ensure_leader_handler()?;\n        let mut lh = LeaderHandler {\n            config: &mut self.engine.config,\n            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n            state: &mut self.engine.state,\n            output: &mut self.engine.output,\n        };\n\n        if !lh.is_lease_valid() {\n            return Err(ForwardToLeader::empty().with_reason(ForwardReason::LeaseExpired));\n        }\n\n        Ok(())\n', TO4),
        ('                if let Some(mut rh) = self.engine.try_replication_handler() {\n                    rh.update_progress(', '                if self.engine.leader.is_some() {\n                    let mut rh = ReplicationHandler {\n                        config: &mut self.engine.config,\n                        leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n                        state: &mut self.engine.state,\n                        output: &mut self.engine.output,\n                    };\n                    rh.update_progress(', TO4),
        ('                if let Some(mut rh) = self.engine.try_replication_handler() {\n                    rh.try_update_leader_clock(', '                if self.engine.leader.is_some() {\n                    let mut rh = ReplicationHandler {\n                        config: &mut self.engine.config,\n                        leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },\n                        state: &mut self.engine.state,\n                        output: &mut self.engine.output,\n                    };\n                    rh.try_update_leader_clock(', TO4),
        ('        self.engine.state.log_progress_mut().try_flush(io_id.clone());\n', '        self.engine.state.io_state.log_progress.try_flush(io_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named\n', T3),
        ('                self.engine.state.log_progress_mut().try_flush(IOId::Log(log_io_id));\n', '                self.engine.state.io_state.log_progress.try_flush(IOId::Log(log_io_id));   // [O3, T3] a `&mut` accessor has no contract: the field is named\n', T3),
        ('                    let st = self.engine.state.io_state_mut();\n', '                    let st = &mut self.engine.state.io_state;   // [O3, T3] a `&mut` accessor has no contract: the field is named\n', T3),
        ('                self.engine.state.apply_progress_mut().try_flush(res.last_applied);\n', '                self.engine.state.io_state.apply_progress.try_flush(res.last_applied);   // [O3, T3] a `&mut` accessor has no contract: the field is named\n', T3),
        ("    pub fn write_entries(\n        &mut self,\n", "    pub(crate) fn write_entries(   // [T13] `pub` on a `pub(crate)` type is `pub(crate)`; Verus rejects a `pub` fn whose contract names a `pub(crate)` spec\n        &mut self,\n", L_O3),
        ("    pub(super) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx) {\n", "    pub(super) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx)\n        requires self.engine.wf(), self.engine.state.has_room(), match self.engine.leader { None => true, Some(l) => match self.engine.state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &(*l).noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == (*l).noop_log_id.leader_id } },   // [B row] a committed entry beyond the leader's noop id is the leader's own (the read index is sound)\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("        payloads: MembershipPayloads,\n        tx: ProgressResponder<ClientWriteResult>,\n    ) {\n", "        payloads: MembershipPayloads,\n        tx: ProgressResponder<ClientWriteResult>,\n    )\n        requires self.engine.wf(), self.engine.state.has_room(), (*self.engine.state.membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("        preconditions: BatchOf<Precondition>,\n        tx: ProgressResponder<ClientWriteResult>,\n    ) {\n", "        preconditions: BatchOf<Precondition>,\n        tx: ProgressResponder<ClientWriteResult>,\n    )\n        requires self.engine.wf(), self.engine.state.has_room(), payload is Membership,   // [K row] the caller bound a membership into the payload (`RaftPayload::with_membership`)\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("        #[cfg(feature = \"runtime-stats\")] proposed_at: InstantOf,\n    ) -> Option<LeaderLogIds<CommittedLeaderIdOf>> {\n", "        #[cfg(feature = \"runtime-stats\")] proposed_at: InstantOf,\n    ) -> Option<LeaderLogIds<CommittedLeaderIdOf>>\n        requires self.engine.wf(), self.engine.state.has_room(), payloads.len() == responders.len(), match self.engine.leader { None => true, Some(l) => <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*l).last_log_id) as int + payloads.len() as int <= u64::MAX as int },   // [K row] the batch fits below u64::MAX   // [K row] one responder per payload (the original's `debug_assert_eq`)\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); if self.engine.leader is Some { Engine::lemma_leader_append_ok(*self.engine.leader.unwrap(), self.engine.state); } }\n", L_O3),
        ("    fn process_pending_reads(&mut self) {\n", "    fn process_pending_reads(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn fail_pending_reads(&mut self) {\n", "    fn fail_pending_reads(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx) {\n", "    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx)\n        requires self.engine.wf(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal> {\n", "    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal>\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn handle_local_io(&mut self, io_id: IOId) {\n", "    fn handle_local_io(&mut self, io_id: IOId)\n        requires self.engine.wf(), self.engine.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn handle_state_machine_result(&mut self, command_result: sm::CommandResult) -> Result<(), Fatal> {\n", "    fn handle_state_machine_result(&mut self, command_result: sm::CommandResult) -> Result<(), Fatal>\n        requires self.engine.wf(), self.engine.state.has_room(),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn handle_tick(&mut self, i: u64) {\n", "    fn handle_tick(&mut self, i: u64)\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn handle_tick_election(&mut self) {\n", "    fn handle_tick_election(&mut self)\n        requires self.engine.wf(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn ensure_leader_handler(&mut self) -> Result<LeaderHandler<'_>, ForwardToLeader> {\n", "    fn ensure_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle\n        requires self.engine.wf(), self.engine.state.has_room(),\n        ensures self.engine == old(self).engine, r is Ok ==> (self.engine.leader matches Some(l) && (*l).transfer_to is None),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        ("    fn ensure_writable_leader_handler(&mut self) -> Result<LeaderHandler<'_>, ForwardToLeader> {\n", "    fn ensure_writable_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle\n        requires self.engine.wf(), self.engine.state.has_room(),\n        ensures self.engine == old(self).engine, r is Ok ==> (self.engine.leader matches Some(l) && (*l).transfer_to is None),\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", L_O3),
        # iteration over a batch (a `Vec` at this type config)
        ("        for c in preconditions {\n", "        for c in preconditions.iter() {\n", T3),
        # clock arithmetic through the glue
        ("        if last_quorum_acked_at.is_some_and(|last_quorum_acked_at| now < last_quorum_acked_at + max_quorum_ack_age) {\n",
         "        if last_quorum_acked_at.is_some_and(|last_quorum_acked_at: InstantOf| now < " + G + "instant_add(last_quorum_acked_at, max_quorum_ack_age)) {\n", T11),
        ("        let min_quorum_acked_at = now - max_quorum_ack_age;\n", "        let min_quorum_acked_at = " + G + "instant_sub(now, max_quorum_ack_age);\n", T11),
        ("        let deadline = now + wait_timeout;\n", "        let deadline = " + G + "instant_add(now, wait_timeout);\n", T11),
        # the batch constructor (a provided trait method, no Verus form) and the responder variant (external type)
        ("            Batch::of([payload]),\n            Batch::of([Some(CoreResponder::Progress(tx))]),\n            #[cfg(feature = \"runtime-stats\")]\n            " + G + "now(),\n",
         "            vec![payload],\n            vec![Some(" + G + "core_responder_progress(tx))],\n", T3, 2),
        # `into_iter().flatten()` and `zip` written as loops (the log-id iterator as in `leader_append_entries`)
        ("                for tx in responders.into_iter().flatten() {\n                    tx.on_complete(Err(err.clone()))\n                }\n",
         "                for resp_tx in responders.into_iter() {\n                    if let Some(tx) = resp_tx {\n                        " + G + "respond(tx, Err(err.clone()));\n                    }\n                }\n", T3),
        ("        for (log_id, resp_tx) in log_ids.clone().into_iter().zip(responders) {\n            if let Some(tx) = resp_tx {\n",
         "        let mut log_id_it = log_ids.clone().into_iter();\n        for resp_tx in responders.into_iter() {\n            let log_id = match log_id_it.next() {\n                Some(log_id) => log_id,\n                None => break,\n            };\n            if let Some(tx) = resp_tx {\n", T3),
        # the progress responder is a host type: its completion goes through the glue
        ("tx.on_complete(Err(", G + "progress_respond(tx, Err(", T11, 7),
        # `Option<&LogId>` ordering written out (`None < Some(_)`)
        ("        if cluster_committed >= Some(noop_log_id) {\n",
         "        if match cluster_committed { Some(c) => *c >= *noop_log_id, None => false } {\n", T3),
        ("        let leader_log_committed = Self::ensure_leader_log_committed(lh.state, lh.leader);\n",
         "        let leader_log_committed = Self::ensure_leader_log_committed(&self.engine.state, match self.engine.leader.as_ref() { Some(l) => &**l, None => { " + U + "; } });   // [TO4]\n", T3),
        # the `runtime-stats` feature does not exist in this crate: its parameter and block are dead
        ("        responders: BatchOf<Option<CoreResponder>>,\n        #[cfg(feature = \"runtime-stats\")] proposed_at: InstantOf,\n",
         "        responders: BatchOf<Option<CoreResponder>>,\n", T9),
        ("        #[cfg(feature = \"runtime-stats\")]\n        {\n            let right = log_ids.last_ref().index() + 1;\n            self.runtime_stats.record_log_stage(Stage::Proposed, right, proposed_at);\n            self.runtime_stats.record_log_stage_now(Stage::Received, right);\n        }\n\n",
         "", T9),
        # `impl Display` arguments are only formatted into (compiled-out) log lines: the callers pass literals
        ("    pub(crate) fn send_heartbeat(&mut self, emitter: impl fmt::Display) -> bool {\n",
         "    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool\n        requires self.engine.wf(), self.engine.state.has_room(),   // [O3 contract]\n    {\n        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }\n", T4),
        ("    fn does_vote_match<V, W>(role: &str, sent_vote: &V, my_vote: Option<&W>, msg: impl fmt::Display) -> bool\n",
         "    fn does_vote_match<V, W>(role: &str, sent_vote: &V, my_vote: Option<&W>, msg: &str) -> bool\n", T4),
        # closure parameter typed
        ("                let make_error = |min_quorum_acked_at| {\n", "                let make_error = |min_quorum_acked_at: InstantOf| {\n", T3),
        # `Option::map` with a closure -> `match`
        ("                    let my_vote = self.engine.candidate_ref().map(|x| x.vote_ref());\n",
         "                    let my_vote = match self.engine.candidate_ref() { Some(x) => Some(x.vote_ref()), None => None };\n", T3),
        ("                    let my_vote = self.engine.pre_candidate_ref().map(|x| x.vote_ref());\n",
         "                    let my_vote = match self.engine.pre_candidate_ref() { Some(x) => Some(x.vote_ref()), None => None };\n", T3),
        ("                    let my_vote = self.engine.leader.as_ref().map(|x| &x.committed_vote);\n",
         "                    let my_vote = match self.engine.leader.as_ref() { Some(x) => Some(&x.committed_vote), None => None };\n", T3),
        ("                let my_vote = self.engine.leader.as_ref().map(|x| &x.committed_vote);\n",
         "                let my_vote = match self.engine.leader.as_ref() { Some(x) => Some(&x.committed_vote), None => None };\n", T3),
        ("        let heartbeat_at = self.engine.leader_ref().map(|l| l.next_heartbeat);\n",
         "        let heartbeat_at = match self.engine.leader_ref() { Some(l) => Some(l.next_heartbeat), None => None };\n", T3),
        ("            if let Some(started) = self.engine.pre_candidate_ref().map(|pc| pc.starting_time()) {\n",
         "            if let Some(started) = (match self.engine.pre_candidate_ref() { Some(pc) => Some(pc.starting_time()), None => None }) {\n", T3),
        # `ref` binding and `index + 1` (saturating, as in the tier)
        ("                if let Some(ref log_id) = log_io_id.log_id {\n                    self.runtime_stats.record_log_stage_now(Stage::Persisted, log_id.index() + 1);\n",
         "                if let Some(log_id) = &log_io_id.log_id {\n                    self.runtime_stats.record_log_stage_now(Stage::Persisted, " + G + "succ(log_id.index()));\n", T3),
        ("                self.runtime_stats.record_log_stage_now(Stage::Applied, res.last_applied.index() + 1);\n",
         "                self.runtime_stats.record_log_stage_now(Stage::Applied, " + G + "succ(res.last_applied.index()));\n", T3),
        # the runtime flags (atomics) and the host config's field through the glue
        ("            if self.runtime_config.enable_heartbeat.load(Ordering::Relaxed) {\n",
         "            if " + G + "enable_heartbeat(self.runtime_config.as_ref()) {\n", T11),
        ("                l.next_heartbeat = " + G + "now() + Duration::from_millis(self.config.heartbeat_interval);\n",
         "                l.next_heartbeat = " + G + "instant_add(" + G + "now(), Duration::from_millis(" + G + "heartbeat_interval(self.config.as_ref())));\n", T11),
        ("        if !self.runtime_config.enable_elect.load(Ordering::Relaxed) {\n",
         "        if !" + G + "enable_elect(self.runtime_config.as_ref()) {\n", T11),
        ("        let pre_vote = self.runtime_config.enable_pre_vote.load(Ordering::Relaxed) && !is_single_campaigner;\n",
         "        let pre_vote = " + G + "enable_pre_vote(self.runtime_config.as_ref()) && !is_single_campaigner;\n", T11),
        ("            election_timeout += self.engine.config.timer_config.smaller_log_timeout;\n",
         "            election_timeout = " + G + "duration_add(election_timeout, self.engine.config.timer_config.smaller_log_timeout);\n", T11),
        ("            if now < started + election_timeout {\n", "            if now < " + G + "instant_add(started, election_timeout) {\n", T11),
    ],
    # the read queue's closure parameter named, so that its specification can be assumed
    ("openraft", "core/linearizable_read/pending_read_queue.rs"): [
        ("    pub(crate) fn drain_expired(\n        &mut self,\n        now: InstantOf,\n        mut make_error: impl FnMut(InstantOf) -> LinearizableReadError,\n    ) {\n",
         "    pub(crate) fn drain_expired<F: FnMut(InstantOf) -> LinearizableReadError>(\n        &mut self,\n        now: InstantOf,\n        mut make_error: F,\n    ) {\n", T4),
    ],
    # the read policy lives outside the region (`raft/mod.rs`, a slice): its conversions stay host code
    ("openraft", "raft/linearizable_read/linearizer_option.rs"): [
        ("    pub(crate) fn from_read_policy(", "    #[verifier::external]\n    pub(crate) fn from_read_policy(", "T6 (host conversion external)"),
        ("impl From<ReadPolicy> for LinearizerOption {\n", "#[verifier::external]\nimpl From<ReadPolicy> for LinearizerOption {\n", "T6 (host conversion external)"),
    ],
}
