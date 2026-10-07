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
    ("openraft", "raft_state/mod.rs"): [
        ("    pub progress_id_gen: SharedIdGenerator,\n}\n",
         "    pub progress_id_gen: SharedIdGenerator,\n\n"
         "    /// [O4] The ghost state: the ghost log, the shadow log and the spec's records (coupling.md §1).\n"
         f"    pub gs: {GS},\n}}\n", L_GHOST),
        ("            progress_id_gen: Default::default(),\n        }\n",
         f"            progress_id_gen: Default::default(),\n            gs: {GS}::new(),   // [O4]\n        }}\n", L_GHOST),
    ],
    ("openraft", "engine/engine_impl.rs"): [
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
        ("                crate::ports::openraft::shims::tracing::info!(\"a quorum would grant the vote; starting a real election\");\n                self.elect();\n",
         "                crate::ports::openraft::shims::tracing::info!(\"a quorum would grant the vote; starting a real election\");\n"
         + pending(1, "self.inv()", "                ") + "                self.elect();\n", L_PEND),
    ],
    ("openraft", "engine/command.rs"): [
        # E1: a state-machine command is not a message (the conversion's specification, deferred by O2)
        ("impl vstd::std_specs::convert::FromSpecImpl<sm::Command> for Command\n{\n    open spec fn obeys_from_spec() -> bool { false }\n    open spec fn from_spec(v: sm::Command) -> Self { arbitrary() }\n}\n",
         "impl vstd::std_specs::convert::FromSpecImpl<sm::Command> for Command\n{\n    open spec fn obeys_from_spec() -> bool { true }   // [O4] the conversion is the variant\n    open spec fn from_spec(v: sm::Command) -> Self { Command::StateMachine { command: v } }\n}\n", L_INV),
    ],
    ("openraft", "engine/handler/vote_handler/mod.rs"): [
        # the following state has no candidate either (the vote request's grant reads the role off them)
        ("(*leader) is None, *config == *old(config), state.wf(), state.io_state == old(state).io_state,",
         "(*leader) is None, (*candidate) is None, (*pre_candidate) is None, *config == *old(config), state.wf(), state.io_state == old(state).io_state,", L_INV),
        ("crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> (*leader) is None, *config == *old(config), state.is_leader_spec(config.id) ==> (*leader) is Some,",
         "crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&state.vote.data.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config), state.is_leader_spec(config.id) ==> (*leader) is Some,", L_INV),
        ("r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> (*leader) is None, *config == *old(config),",
         "r is Ok && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != config.id ==> (*leader) is None && (*candidate) is None && (*pre_candidate) is None, *config == *old(config),", L_INV),
    ],
    ("openraft", "raft/message/vote.rs"): [
        ("    pub fn new(vote: &VoteOf, last_log_id: Option<LogIdOf>, granted: bool) -> Self {\n",
         "    pub fn new(vote: &VoteOf, last_log_id: Option<LogIdOf>, granted: bool) -> (r: Self)\n        ensures r.vote == *vote, r.vote_granted == granted, r.last_log_id == last_log_id,\n    {\n", L_INV),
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
        ("            self.engine.pre_elect();\n", pending(3, "self.engine.inv()", "            ") + "            self.engine.pre_elect();\n", L_PEND),
        ("            self.engine.elect();\n", pending(2, "self.engine.inv()", "            ") + "            self.engine.elect();\n", L_PEND),
    ],
}

# Functions that record (they change the ghost state): no frame. Keyed by file, the function names.
GS_SKIP = {
    ("openraft", "engine/engine_impl.rs"): {"elect", "elect_by_leadership_transfer", "do_elect", "pre_elect", "handle_pre_vote_resp", "handle_vote_req"},
}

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
        pm = re.search(r"\b(\w+): &mut RaftState\b", params)
        if pm:
            v = pm.group(1)
            frames.append(f"{v}.gs == old({v}).gs")
        elif "&mut self" in params and impl == "RaftState":
            frames.append("self.gs == old(self).gs")
        elif "&mut self" in params and impl == "Engine":
            frames.append("self.state.gs == old(self).state.gs")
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
