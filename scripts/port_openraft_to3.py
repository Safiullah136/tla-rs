# [O2, TO3] The handler borrow rewrite. openraft's handlers are structs of `&mut` references into the
# Engine (config, leader, state, output, …), built for one call. Verus cannot relate such a field to the
# Engine's field in a specification (probe 2026-10-06), so no Engine-level invariant can enter or leave a
# handler. Here every handler method with a `self` receiver becomes an associated function whose
# parameters are the struct's fields, in the struct's order; its body refers to them by name; a call to
# another handler passes the fields on. The structs and their constructors stay (the lifted carrier and
# the tests build them); the Engine calls the functions with its own fields. Logic, statement order and
# the call graph are unchanged.
import re

# handler name -> (file, [(field, parameter type)])
HANDLERS = {
    "EstablishHandler": ("engine/handler/establish_handler/mod.rs",
        [("config", "&mut EngineConfig"), ("leader", "&mut LeaderState")]),
    "FollowingHandler": ("engine/handler/following_handler/mod.rs",
        [("leader_vote", "&CommittedVoteOf"), ("config", "&mut EngineConfig"), ("state", "&mut RaftState"), ("output", "&mut EngineOutput")]),
    "LeaderHandler": ("engine/handler/leader_handler/mod.rs",
        [("config", "&mut EngineConfig"), ("leader", "&mut Leader<LeaderQuorumSet>"), ("state", "&mut RaftState"), ("output", "&mut EngineOutput")]),
    "LogHandler": ("engine/handler/log_handler/mod.rs",
        [("config", "&mut EngineConfig"), ("state", "&mut RaftState"), ("output", "&mut EngineOutput")]),
    "ReplicationHandler": ("engine/handler/replication_handler/mod.rs",
        [("config", "&mut EngineConfig"), ("leader", "&mut Leader<LeaderQuorumSet>"), ("state", "&mut RaftState"), ("output", "&mut EngineOutput")]),
    "ServerStateHandler": ("engine/handler/server_state_handler/mod.rs",
        [("config", "&EngineConfig"), ("state", "&mut RaftState")]),
    "SnapshotHandler": ("engine/handler/snapshot_handler/mod.rs",
        [("state", "&mut RaftState"), ("output", "&mut EngineOutput")]),
    "VoteHandler": ("engine/handler/vote_handler/mod.rs",
        [("config", "&mut EngineConfig"), ("state", "&mut RaftState"), ("output", "&mut EngineOutput"),
         ("leader", "&mut LeaderState"), ("candidate", "&mut CandidateState"), ("pre_candidate", "&mut CandidateState")]),
}
FILE_TO_HANDLER = {v[0]: k for k, v in HANDLERS.items()}

# getter method of a handler -> (callee handler, argument expressions in the callee's field order)
GETTERS = {
    "FollowingHandler": {"log_handler": ("LogHandler", ["config", "state", "output"]),
                         "snapshot_handler": ("SnapshotHandler", ["state", "output"]),
                         "server_state_handler": ("ServerStateHandler", ["&*config", "state"])},
    "LeaderHandler": {"replication_handler": ("ReplicationHandler", ["config", "leader", "state", "output"])},
    "ReplicationHandler": {"log_handler": ("LogHandler", ["config", "state", "output"])},
    "VoteHandler": {"server_state_handler": ("ServerStateHandler", ["&*config", "state"]),
                    "replication_handler": ("ReplicationHandler", ["config", "(match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!(\"There is no leader\"); } })", "state", "output"]),
                    "leader_handler": ("LeaderHandler", ["config", "(match leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!(\"There is no leader\"); } })", "state", "output"])},
}

LABEL = "TO3 (handler borrow: method -> associated function over the Engine's fields)"
FN_SIG = re.compile(r"^(\s*)(pub(\([a-z]+\))? )?fn ([a-z_0-9]+)(<[^>]*>)?\((&mut self|&self|mut self|self)(,\s*|\))")
GETTER_FN = re.compile(r"^\s*(pub(\([a-z]+\))? )?fn ([a-z_]*_handler)\(&mut self\)")

def _block_end(lines, j):
    from port_seed_openraft import block_end
    return block_end(lines, j)

def transform_handler(lines, handler, counts):
    fields = HANDLERS[handler][1]
    names = [f for f, _ in fields]
    params = ", ".join(f"{f}: {t}" for f, t in fields)
    own_args = ", ".join(names)
    getters = GETTERS.get(handler, {})
    out = list(lines)
    n = 0
    # 1. drop the getter methods (they built another handler from this one's fields)
    i = 0
    while i < len(out):
        if GETTER_FN.match(out[i]):
            j = i
            while not out[j].rstrip().endswith("{"):
                j += 1
            k = _block_end(out, j)
            s = i
            while s > 0 and (out[s - 1].strip().startswith("#[") or out[s - 1].strip().startswith("///")):
                s -= 1
            e = k + 1
            if e < len(out) and out[e].strip() == "":
                e += 1
            del out[s:e]
            n += 1
            continue
        i += 1
    # 2. own methods (with a self receiver)
    own = set()
    for i, l in enumerate(out):
        m = FN_SIG.match(l)
        if m:
            own.add(m.group(4))
        elif l.strip() in ("&mut self,", "&self,", "mut self,", "self,"):
            m = re.match(r"^\s*(pub(\([a-z]+\))? )?fn ([a-z_0-9]+)(<[^>]*>)?\($", out[i - 1])
            if m:
                own.add(m.group(3))
    # 3. bindings `let mut VAR = self.GETTER();`
    var_callee = {}
    text = "\n".join(out)
    def bind(m):
        var, getter = m.group(1), m.group(2)
        if getter in getters:
            var_callee[var] = getters[getter]
            return ""
        return m.group(0)
    text = re.sub(r"^\s*let (?:mut )?(\w+) = self\.([a-z_]*_handler)\(\);\n", bind, text, flags=re.M)
    # 4. calls through a getter or a bound handler
    for getter, (callee, args) in getters.items():
        text, c = re.subn(r"self\." + getter + r"\(\)\.([a-z_0-9]+)\(", lambda m: f"{callee}::{m.group(1)}({', '.join(args)}, ", text)
        n += c
    for var, (callee, args) in var_callee.items():
        text, c = re.subn(r"\b" + var + r"\.([a-z_0-9]+)\(", lambda m: f"{callee}::{m.group(1)}({', '.join(args)}, ", text)
        n += c
    # 5. calls to own methods
    for name in own:
        text, c = re.subn(r"self\." + name + r"\(\)", f"Self::{name}({own_args})", text)
        n += c
        text, c2 = re.subn(r"self\." + name + r"\(", f"Self::{name}({own_args}, ", text)
        n += c2
    out = text.split("\n")
    # 6. signatures: one-line `fn m(&mut self, …)` and multi-line `fn m(\n    &mut self,\n …`
    for i, l in enumerate(out):
        m = FN_SIG.match(l)
        if m:
            rest = l[m.end():]
            sep = ", " if m.group(7).startswith(",") else ")"
            out[i] = f"{m.group(1)}{m.group(2) or ''}fn {m.group(4)}{m.group(5) or ''}({params}{sep}{rest}"
            n += 1
        elif l.strip() in ("&mut self,", "&self,", "mut self,", "self,") and re.match(r"^\s*(pub(\([a-z]+\))? )?fn [a-z_0-9]+(<[^>]*>)?\($", out[i - 1]):
            ind = l[: len(l) - len(l.lstrip())]
            out[i] = "\n".join(f"{ind}{f}: {ty}," for f, ty in fields)
            n += 1
    # 7. field references
    text = "\n".join(out)
    for f in names:
        # `&mut self.f` / `&self.f` took a reference to the reference field; the parameter is reborrowed
        text, c = re.subn(r"&mut self\." + f + r"\b(?![.\[])", f"&mut *{f}", text); n += c
        text, c = re.subn(r"&self\." + f + r"\b(?![.\[])", f"&*{f}", text); n += c
        text, c = re.subn(r"\bself\." + f + r"\b", f, text); n += c
    # 8. a call that had no arguments now ends in `, )`
    text, c = re.subn(r", \)", ")", text); n += c
    # 9. a local that shadows the field it is stored into (the field is now a parameter of the same name)
    for a, b in HANDLER_FIXUPS.get(handler, ()):
        assert text.count(a) == 1, ("TO3 handler fixup", handler, a[:60], text.count(a))
        text = text.replace(a, b); n += 1
    out = text.split("\n")
    counts[LABEL] = counts.get(LABEL, 0) + n
    return out

HANDLER_FIXUPS = {
    "EstablishHandler": [(
        "        let leader = candidate.into_leader();\n        *leader = Some(Box::new(leader));\n",
        "        let new_leader = candidate.into_leader();\n        *leader = Some(Box::new(new_leader));\n"),
        ],
    "VoteHandler": [(
        "        let leader = state.new_leader();\n        let leader_vote = leader.committed_vote_ref().clone();\n        *leader = Some(Box::new(leader));\n",
        "        let new_leader = state.new_leader();\n        let leader_vote = new_leader.committed_vote_ref().clone();\n        *leader = Some(Box::new(new_leader));\n")],
}

# The Engine's fields in each handler's order (the Engine calls the functions directly).
ENGINE_ARGS = {
    "VoteHandler": "&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate",
    "LogHandler": "&mut self.config, &mut self.state, &mut self.output",
    "SnapshotHandler": "&mut self.state, &mut self.output",
    "ServerStateHandler": "&self.config, &mut self.state",
    "EstablishHandler": "&mut self.config, &mut self.leader",
    "FollowingHandler": "&leader_vote, &mut self.config, &mut self.state, &mut self.output",
    "ReplicationHandler": "&mut self.config, leader, &mut self.state, &mut self.output",
    "LeaderHandler": "&mut self.config, leader, &mut self.state, &mut self.output",
}
LEADER_OR_ABORT = """let leader = match self.leader.as_mut() {
    Some(x) => &mut **x,
    None => {
        crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication");
    }
};
"""
def E(h): return ENGINE_ARGS[h]

# (old, new, count). Both are written at indentation 0; the match captures the site's indentation and the
# replacement takes it. Multi-line entries keep their relative indentation.
ENGINE_SITES = [
    ("self.vote_handler().update_internal_server_state();\n", f"VoteHandler::update_internal_server_state({E('VoteHandler')});\n", 2),
    ("self.following_handler().do_append_entries(vec![entry]);\n",
     f"let leader_vote = self.following_leader_vote();\nFollowingHandler::do_append_entries({E('FollowingHandler')}, vec![entry]);\n", 1),
    ("self.vote_handler().update_vote(&new_vote).unwrap_glue();\n", f"VoteHandler::update_vote({E('VoteHandler')}, &new_vote).unwrap_glue();\n", 1),
    ("self.server_state_handler().update_server_state_if_changed();\n", f"ServerStateHandler::update_server_state_if_changed({E('ServerStateHandler')});\n", 1),
    ("let res = self.vote_handler().update_vote(&req.vote);\n", f"let res = VoteHandler::update_vote({E('VoteHandler')}, &req.vote);\n", 1),
    ("self.vote_handler().update_vote(&vote).ok();\n", f"VoteHandler::update_vote({E('VoteHandler')}, &vote).ok();\n", 2),
    ("self.vote_handler().update_vote(vote)?;\n", f"VoteHandler::update_vote({E('VoteHandler')}, vote)?;\n", 1),
    ("let mut fh = self.following_handler();\nfh.ensure_log_consecutive(segment.prev_log_id.as_ref())?;\nfh.append_entries(segment.prev_log_id, segment.entries);\n",
     f"let leader_vote = self.following_leader_vote();\nFollowingHandler::ensure_log_consecutive({E('FollowingHandler')}, segment.prev_log_id.as_ref())?;\nproof {{ assert(self.state.accept_vote_ok(leader_vote)) by {{ reveal(RaftState::wf); }} }}   // [O3] the accepted io is at most the (committed) vote\nFollowingHandler::append_entries({E('FollowingHandler')}, segment.prev_log_id, segment.entries);\n", 1),
    ("let vote_res = self.vote_handler().accept_vote(&vote, tx, |state, _rejected| {\n", f"let vote_res = VoteHandler::accept_vote({E('VoteHandler')}, &vote, tx, |state, _rejected| {{\n", 1),
    ("let mut fh = self.following_handler();\n", "let leader_vote = self.following_leader_vote();\n", 1),
    ("let cond = fh.install_full_snapshot(snapshot);\n", f"let cond = FollowingHandler::install_full_snapshot({E('FollowingHandler')}, snapshot);\n", 1),
    ("let mut h = self.snapshot_handler();\n\nlet updated = h.update_snapshot(meta);\n", f"let updated = SnapshotHandler::update_snapshot({E('SnapshotHandler')}, meta);\n", 1),
    ("self.log_handler().schedule_policy_based_purge();\n", f"LogHandler::schedule_policy_based_purge({E('LogHandler')});\n", 1),
    ("self.replication_handler().try_purge_log();\n", LEADER_OR_ABORT + f"ReplicationHandler::try_purge_log({E('ReplicationHandler')});\n", 1),
    ("self.log_handler().purge_log();\n", f"LogHandler::purge_log({E('LogHandler')});\n", 1),
    ("self.log_handler().update_purge_upto(log_id);\n", f"LogHandler::update_purge_upto({E('LogHandler')}, log_id);\n", 1),
    ('let Some(mut lh) = self.try_leader_handler().ok() else {\n    crate::ports::openraft::shims::tracing::info!(\n        "{}: this node is not a Leader, ignore transfer Leader: to: {}",\n        func_name!(),\n        to\n    );\n    return;\n};\n\nlh.transfer_leader(to);\n',
     'let leader = match self.leader.as_mut() {\n    Some(x) => x,\n    None => {\n        crate::ports::openraft::shims::tracing::info!(\n            "{}: this node is not a Leader, ignore transfer Leader: to: {}",\n            func_name!(),\n            to\n        );\n        return;\n    }\n};\n\n' + f"LeaderHandler::transfer_leader({E('LeaderHandler')}, to);\n", 1),
    ("let established = self.establish_handler().establish(candidate);\n", f"let established = EstablishHandler::establish({E('EstablishHandler')}, candidate);\n", 1),
    ("self.replication_handler().rebuild_replication_streams(true);\n", LEADER_OR_ABORT + f"ReplicationHandler::rebuild_replication_streams({E('ReplicationHandler')}, true);\n", 1),
    ("let _res = self.vote_handler().update_vote(&vote.clone().into_vote());\n", f"let _res = VoteHandler::update_vote({E('VoteHandler')}, &vote.clone().into_vote());\n", 1),
    ("self.try_leader_handler().unwrap_glue().leader_append_entries(vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);\n",
     LEADER_OR_ABORT + f"LeaderHandler::leader_append_entries({E('LeaderHandler')}, vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);\n", 1),
    # the following handler's constructor becomes the computation of its vote (the fields are the Engine's)
    ("pub(crate) fn following_handler(&mut self) -> FollowingHandler<'_> {\n", "pub(crate) fn following_leader_vote(&mut self) -> (r: crate::ports::openraft::type_config::alias::CommittedVoteOf)\n    requires self.leader is None, self.state.vote.data.committed,   // [O3] the following state's leader vote is the committed current vote\n    ensures r.leader_id == self.state.vote.data.leader_id, *self == *old(self),\n{\n", 1),
    ("FollowingHandler {\n    leader_vote: leader_vote.to_committed(),\n    config: &mut self.config,\n    state: &mut self.state,\n    output: &mut self.output,\n}\n",
     "leader_vote.to_committed()\n", 1),
]

def _indented_regex(a):
    ls = a.rstrip("\n").split("\n")
    parts = []
    for k, l in enumerate(ls):
        parts.append(re.escape(l) if l else "")
    body = "\n".join((r"\1" if l else "") + e for l, e in zip(ls, parts))
    return re.compile(r"^( *)" + body[len(r"\1"):] + r"\n", re.M)

def transform_engine(lines, counts):
    text = "\n".join(lines); n = 0
    for a, b, want in ENGINE_SITES:
        rx = _indented_regex(a)
        def rep(m):
            ind = m.group(1)
            return "".join((ind + l if l else "") + "\n" for l in b.rstrip("\n").split("\n"))
        text, c = rx.subn(rep, text)
        assert c == want, ("TO3 engine site", a[:80], c)
        n += c
    counts[LABEL] = counts.get(LABEL, 0) + n
    return text.split("\n")

# The lifted carrier (outside verus!) keeps the handler values it gets from the Engine's constructors and
# calls the associated functions with their fields.
def carrier_args(var, handler):
    return ", ".join(f"&mut *{var}.{f}" if t.startswith("&mut") else f"&*{var}.{f}" for f, t in HANDLERS[handler][1])

CARRIER_RULES = [
    (re.compile(r"\blh\.(get_read_log_id|send_heartbeat|is_lease_valid|leader_append_entries)\("),
     lambda m: f"LeaderHandler::{m.group(1)}({carrier_args('lh', 'LeaderHandler')}" + (", " if m.group(1) in ("send_heartbeat", "leader_append_entries") else "")),
    (re.compile(r"\brh\.(update_progress|try_update_leader_clock|update_local_progress)\("),
     lambda m: f"ReplicationHandler::{m.group(1)}({carrier_args('rh', 'ReplicationHandler')}, "),
    (re.compile(r"self\.engine\.vote_handler\(\)\.update_vote\("),
     lambda m: "VoteHandler::update_vote(&mut self.engine.config, &mut self.engine.state, &mut self.engine.output, &mut self.engine.leader, &mut self.engine.candidate, &mut self.engine.pre_candidate, "),
    (re.compile(r"self\.engine\.replication_handler\(\)\.update_local_progress\("),
     lambda m: "{ let mut rh = ReplicationHandler { config: &mut self.engine.config, leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!(\"There is no leader\"); } }, state: &mut self.engine.state, output: &mut self.engine.output }; ReplicationHandler::update_local_progress(" + carrier_args('rh', 'ReplicationHandler') + ", "),   # [TO4]
    (re.compile(r"^(\s*)let lh = (self\.engine\.try_leader_handler\(\)\?|self\.ensure_leader_handler\(\)\?);", re.M), lambda m: f"{m.group(1)}let mut lh = {m.group(2)};"),
]

CARRIER_USES = ("use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;\n",
                "use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;\n"
                "use crate::ports::openraft::engine::handler::replication_handler::ReplicationHandler;\n"
                "use crate::ports::openraft::engine::handler::vote_handler::VoteHandler;\n")

def transform_carrier(lines, counts):
    text = "\n".join(lines); n = 0
    if CARRIER_USES[0] in text and CARRIER_USES[1] not in text:
        text = text.replace(CARRIER_USES[0], CARRIER_USES[1], 1); n += 1
    for rx, rep in CARRIER_RULES:
        text, c = rx.subn(rep, text); n += c
    # close the block opened for update_local_progress
    text, c = re.subn(r"(ReplicationHandler::update_local_progress\([^;]*\));", r"\1; }", text); n += 0
    counts[LABEL] = counts.get(LABEL, 0) + n
    return text.split("\n")
