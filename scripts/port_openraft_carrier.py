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

CARRIER = {
    ("openraft", "core/raft_core.rs"): [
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
         "        let leader_log_committed = Self::ensure_leader_log_committed(&*lh.state, &*lh.leader);\n", T3),
        # the `runtime-stats` feature does not exist in this crate: its parameter and block are dead
        ("        responders: BatchOf<Option<CoreResponder>>,\n        #[cfg(feature = \"runtime-stats\")] proposed_at: InstantOf,\n",
         "        responders: BatchOf<Option<CoreResponder>>,\n", T9),
        ("        #[cfg(feature = \"runtime-stats\")]\n        {\n            let right = log_ids.last_ref().index() + 1;\n            self.runtime_stats.record_log_stage(Stage::Proposed, right, proposed_at);\n            self.runtime_stats.record_log_stage_now(Stage::Received, right);\n        }\n\n",
         "", T9),
        # `impl Display` arguments are only formatted into (compiled-out) log lines: the callers pass literals
        ("    pub(crate) fn send_heartbeat(&mut self, emitter: impl fmt::Display) -> bool {\n",
         "    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool {\n", T4),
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
