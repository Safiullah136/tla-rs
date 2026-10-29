#!/usr/bin/env python3
"""[O6 fork] The adapter edits: openraft's runtime meets the port's interfaces (port-audit.md §13).

Each edit is at a call site whose shape the port changed, or restores a derive the port dropped. The
port's text is not changed here except for the derives and macros the seed dropped (TO2), which the
fork restores because the runtime needs them (`add_async_trait` makes the storage traits' futures
`Send`; `VariantName` gives the command and notification names the runtime statistics index by).
Usage: fork_adapt.py FORK_SRC"""
import os, re, shutil, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "../../../.."))
F = sys.argv[1]
P = os.path.join(F, "ports/openraft")
ORIG = os.path.join(ROOT, "third_party/openraft/openraft/src")
n = {"edit": 0, "restore": 0}

def edit(rel, old, new, count=1, why=""):
    p = os.path.join(F, rel)
    s = open(p).read()
    k = s.count(old)
    assert k == count, f"{rel}: expected {count} of {old!r}, found {k}"
    open(p, "w").write(s.replace(old, new))
    n["edit"] += k

def regex(rel, pat, rep, why=""):
    p = os.path.join(F, rel)
    s = open(p).read()
    s2, k = re.subn(pat, rep, s, flags=re.M)
    assert k > 0, f"{rel}: no match for {pat}"
    open(p, "w").write(s2)
    n["edit"] += k

def host_files():
    for r, _, fs in os.walk(F):
        if r.startswith(os.path.join(F, "ports")) or r.startswith(os.path.join(F, "protocol")):
            continue
        for f in fs:
            if f.endswith(".rs"):
                yield os.path.join(r, f)

# ---- restored derives and macros (TO2) in the port copy ----
for rel in ["storage/log_reader_ext.rs", "storage/v2/raft_log_reader.rs", "storage/v2/raft_log_storage.rs",
            "storage/v2/raft_snapshot_builder.rs", "storage/v2/raft_state_machine.rs"]:
    o = open(os.path.join(ORIG, rel)).read()
    traits = re.findall(r"#\[add_async_trait\]\s*\n(?:\s*#\[[^\n]*\]\s*\n)*\s*pub trait (\w+)", o)
    p = os.path.join(P, rel)
    s = open(p).read()
    for t in traits:
        s, k = re.subn(r"^(pub trait %s\b)" % t, r"#[openraft_macros::add_async_trait]\n\1", s, flags=re.M)
        assert k == 1, (rel, t)
        n["restore"] += 1
    open(p, "w").write(s)
for rel, enums in [("engine/command_name.rs", {"SMCommandName": "SM::", "CommandName": None}),
                   ("core/notification_name.rs", {"NotificationName": "Notify::"})]:
    p = os.path.join(P, rel)
    s = open(p).read()
    for e, prefix in enums.items():
        attr = "#[derive(openraft_macros::VariantName)]\n"
        if prefix:
            attr += f'#[variant_name(prefix = "{prefix}")]\n'
        s, k = re.subn(r"^(pub enum %s\b)" % e, attr + r"\1", s, flags=re.M)
        assert k == 1, (rel, e)
        n["restore"] += 1
    open(p, "w").write(s)

# ---- host code the port leaves out ----
shutil.copy(os.path.join(G, "fork_impls.rs"), os.path.join(F, "fork_impls.rs"))
with open(os.path.join(F, "lib.rs"), "a") as fh:
    fh.write("\n// [O6 fork] host code the port leaves out (fork_impls.rs)\nmod fork_impls;\n")
# the read handle's await half (`Linearizer::await_ready`): the host file, mounted beside the port's module
edit("raft/mod.rs", "pub(crate) mod stream_append;\n",
     "pub(crate) mod stream_append;\n#[path = \"linearizable_read/linearizer.rs\"]\nmod linearizer_host;\n")

# ---- T4: the port's signatures ----
for p in host_files():
    s = open(p).read()
    # `voter_ids()` returns a `Vec` in the port (an iterator in openraft)
    s2, k = re.subn(r"\.voter_ids\(\)\.(?!into_iter\b|len\b|contains\b|is_empty\b|iter\b)", ".voter_ids().into_iter().", s)
    # the state machine's snapshot data is `()` in the port's type configuration
    s2, k2 = re.subn(r"\bSM: RaftStateMachine\b(?!<)", "SM: RaftStateMachine<SnapshotData = ()>", s2)
    if k or k2:
        open(p, "w").write(s2); n["edit"] += k + k2
# `VoteResponse::new` takes the vote by reference (T4: `&Vote` for `impl Borrow`)
for rel in ["network/v2/network.rs", "network/vote_trait.rs"]:
    edit(rel, "VoteResponse::new(rpc.vote, None, true)", "VoteResponse::new(&rpc.vote, None, true)")
edit("core/raft_core.rs", "resp: VoteResponse::new(vote, None, true),", "resp: VoteResponse::new(&vote, None, true),")
# the batch type is `Vec` in the port's configuration, where `as_ref()` is ambiguous
edit("core/raft_msg/external_command.rs", "to.as_ref().display()", "to.as_slice().display()")
edit("core/raft_msg/mod.rs", "preconditions.as_ref().display()", "preconditions.as_slice().display()", 2)
edit("raft/api/management.rs", "preconditions.as_ref().iter()", "preconditions.as_slice().iter()")
edit("core/raft_core.rs", "entries.as_ref().display_n(10)", "entries.as_slice().display_n(10)")

# ---- TO3/TO4: the handler call forms ----
RH = "crate::engine::handler::replication_handler::ReplicationHandler"
SH = "crate::engine::handler::snapshot_handler::SnapshotHandler"
edit("core/raft_core.rs", "self.core.engine.snapshot_handler().trigger_snapshot()",
     f"{SH}::trigger_snapshot(&mut self.core.engine.state, &mut self.core.engine.output)")
edit("core/raft_core.rs", """        if let Ok(mut lh) = self.core.engine.try_leader_handler() {
            lh.replication_handler().initiate_replication();
        }""", f"""        if self.core.engine.try_leader_handler().is_ok() {{
            let rh = self.core.engine.replication_handler();
            {RH}::initiate_replication(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output);
        }}""")
edit("core/raft_core.rs", """                let res = match self.core.engine.try_leader_handler() {
                    Ok(mut l) => {
                        let res = l.replication_handler().allow_next_revert(to, allow);""", f"""                let res = match self.core.engine.try_leader_handler() {{
                    Ok(()) => {{
                        let rh = self.core.engine.replication_handler();
                        let res = {RH}::allow_next_revert(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, to, allow);""")
edit("core/raft_core.rs", """        let Ok(lh) = self.core.engine.try_leader_handler() else {
            // No longer a leader
            return;
        };

        let committed_vote = lh.leader.committed_vote.clone();
        let membership_log_id = lh.state.membership_state.effective().log_id();""", """        if self.core.engine.try_leader_handler().is_err() {
            // No longer a leader
            return;
        }
        let engine = &self.core.engine;
        let lh_leader = engine.leader.as_ref().unwrap();

        let committed_vote = lh_leader.committed_vote.clone();
        let membership_log_id = engine.state.membership_state.effective().log_id();""")
edit("core/raft_core.rs", "let cluster_committed = lh.state.cluster_committed().cloned();",
     "let cluster_committed = engine.state.cluster_committed().cloned();")
edit("core/raft_core.rs", "let leader = &*lh.leader;", "let leader = lh_leader;")
# the lifted append-entries handler carries the request's read context as a ghost argument
edit("core/raft_core.rs", "self.core.handle_append_entries_request(rpc, tx);",
     "self.core.handle_append_entries_request(rpc, tx, vstd::prelude::Ghost::assume_new());")

# ---- the state machine is erased from the port's state-machine command ----
edit("core/sm/worker.rs", """                Command::ExternalFunc { func } => {
                    tracing::debug!("{}: run user defined ExternalFunc", func_name!());
                    func(&mut self.state_machine).await;
                }""", """                Command::ExternalFunc { func } => {
                    // [O6 fork] the port's command carries `ExternalFunc` over `()` (SM erased, T4): not run
                    let _ = func;
                    tracing::warn!("{}: ExternalFunc is not supported by the fork", func_name!());
                }""")
regex("raft/mod.rs", r"func: Box::new\(move \|sm\| req\(sm\)\),",
      "func: { let _ = req; unimplemented!(\"[O6 fork] ExternalFunc: the port's state-machine command carries no SM\") },")

# ---- the storage helper builds the port's state ----
edit("storage/helper.rs", "            io_state: Valid::new(io_state),", "            io_state,")
edit("storage/helper.rs", "            progress_id_gen: SharedIdGenerator::new(),\n        })",
     "            progress_id_gen: SharedIdGenerator::new(),\n            gs: crate::ports::openraft::coupling::gstate::GhostState::new(),\n        })")
edit("storage/helper.rs", "let log_ids = log_reader.get_key_log_ids(first..=last).await.sto_read_logs()?;",
     "let log_ids = crate::fork_impls::get_key_log_ids(first..=last, &mut log_reader).await?;")

# ---- the runtime types whose only use of SM was its snapshot data (now `()`, T4): a marker field ----
PD = "std::marker::PhantomData"
edit("core/sm/handle.rs", "    pub(in crate::core::sm) cmd_tx: MpscSenderOf<sm::Command>,\n",
     f"    pub(in crate::core::sm) cmd_tx: MpscSenderOf<sm::Command>,\n    pub(in crate::core::sm) _sm: {PD}<SM>,\n")
edit("core/sm/worker.rs", "        Handle { cmd_tx, join_handle }", f"        Handle {{ cmd_tx, join_handle, _sm: {PD} }}")
edit("core/sm/handle.rs", "        SnapshotReader {\n            cmd_tx: self.cmd_tx.downgrade(),\n        }",
     f"        SnapshotReader {{\n            cmd_tx: self.cmd_tx.downgrade(),\n            _sm: {PD},\n        }}")
regex("core/sm/handle.rs", r"(pub\(crate\) struct SnapshotReader<SM = \(\)>\nwhere\n    SM: RaftStateMachine<SnapshotData = \(\)>,\n\{\n)",
      r"\1    _sm: std::marker::PhantomData<SM>,\n")
edit("core/raft_msg/install_full_snapshot_request.rs", "    pub(crate) tx: OneshotSenderOf<SnapshotResponse>,\n",
     f"    pub(crate) tx: OneshotSenderOf<SnapshotResponse>,\n    pub(crate) _sm: {PD}<SM>,\n")
edit("raft/api/protocol.rs", "InstallFullSnapshotRequest { vote, snapshot, tx }", f"InstallFullSnapshotRequest {{ vote, snapshot, tx, _sm: {PD} }}")
edit("replication/snapshot_transmitter.rs", "    pub(crate) replication_context: ReplicationContext,\n",
     f"    pub(crate) replication_context: ReplicationContext,\n    _sm: {PD}<SM>,\n")
edit("replication/snapshot_transmitter.rs", "            backoff: None,\n            snapshot_reader,\n",
     f"            backoff: None,\n            snapshot_reader,\n            _sm: {PD},\n")
# the read handle's state: the host's await half reads it (private in the port's struct)
edit("ports/openraft/raft/linearizable_read/linearizer.rs", "    state: LinearizeState,\n", "    pub(crate) state: LinearizeState,\n")
# `learner_ids()` returns a `Vec` in the port, too
edit("raft/mod.rs", "membership.membership().learner_ids().collect::<Vec<_>>()", "membership.membership().learner_ids()")
# `should_snapshot` takes a `Deref` to the state (`Valid<RaftState>` in openraft; the port erases `Valid`)
edit("core/raft_core.rs", ".should_snapshot(&self.core.engine.state, ", ".should_snapshot(&&self.core.engine.state, ")
edit("core/raft_core.rs", "preconditions.as_ref().display()", "preconditions.as_slice().display()", 2)
print(f"fork adapt: {n['edit']} host edits, {n['restore']} derives/macros restored")
