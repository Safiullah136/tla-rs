#!/usr/bin/env python3
"""[O6 fork] `RaftCore` runs the port's lifted protocol methods (port-audit.md §13).

The port lifts 19 methods of `RaftCore` (and two free items) into the carrier `CoreProtocol`, which
holds the seven `RaftCore` fields they touch plus two stats fields of its own. In the fork:
 - those methods and items are removed from `core/raft_core.rs`;
 - the seven fields become one field `core: CoreProtocol` (RaftCore keeps its own `runtime_stats` and
   `metrics_recorder`, which its host code feeds; the carrier's are the port's no-op stand-ins);
 - `self.<field>` becomes `self.core.<field>`, and a call of a lifted method becomes a call on the
   carrier;
 - `Raft::new` builds the carrier.
Usage: fork_core.py FORK_SRC"""
import os, re, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "../../../.."))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from port_openraft_expansions import LIFTS  # noqa: E402

F = sys.argv[1]
CARRIER = "crate::ports::openraft::core::protocol::CoreProtocol"
FIELDS = ["id", "config", "runtime_config", "engine", "client_responders", "pending_reads", "pending_read_deadline_notifier"]
items = LIFTS[("openraft", "core/raft_core.rs")]["items"]
methods = [n for k, n in items if k == "method"]

p = os.path.join(F, "core/raft_core.rs")
lines = open(p).read().split("\n")

def drop_block(lines, start):
    """drop the item starting at `start` (with its preceding attributes and doc comments) to its closing brace"""
    si = start
    while si > 0 and lines[si - 1].strip().startswith(("#[", "///")):
        si -= 1
    depth = 0; j = start; seen = False
    while j < len(lines):
        depth += lines[j].count("{") - lines[j].count("}")
        if "{" in lines[j]:
            seen = True
        if seen and depth == 0:
            break
        j += 1
    return lines[:si] + lines[j + 1:]

n_drop = 0
for name in methods:
    rx = re.compile(r"^    (pub(\([a-z]+\))? )?(async )?fn %s\b" % name)
    i = next(i for i, l in enumerate(lines) if rx.match(l))
    lines = drop_block(lines, i); n_drop += 1
for head in [r"^pub\(crate\) struct ApplyResult\b", r"^impl Debug for ApplyResult\b", r"^impl fmt::Display for ApplyResult\b",
             r"^fn apply_membership_to_payload\b"]:
    rx = re.compile(head)
    i = next(i for i, l in enumerate(lines) if rx.match(l))
    lines = drop_block(lines, i); n_drop += 1

# the struct's fields
s = "\n".join(lines)
m = re.search(r"^pub struct RaftCore<[^\n]*\n(where\n(?:    [^\n]*\n)*)?\{\n", s, re.M)
assert m, "RaftCore struct"
body_start = m.end()
body_end = s.index("\n}\n", body_start)
body = s[body_start:body_end].split("\n")
out = []
k = 0
first = True
while k < len(body):
    l = body[k]
    fm = re.match(r"^    pub\(crate\) (\w+):", l)
    if fm and fm.group(1) in FIELDS:
        while out and out[-1].strip().startswith(("///", "#[")):
            out.pop()
        if first:
            out.append("    /// [O6 fork] the fields the lifted protocol methods touch, in the port's carrier")
            out.append(f"    pub(crate) core: {CARRIER},")
            first = False
        k += 1
        continue
    out.append(l)
    k += 1
s = s[:body_start] + "\n".join(out) + s[body_end:]

# field accesses and lifted calls
for f in FIELDS:
    s = re.sub(r"\bself(\s*)\.%s\b" % f, r"self\1.core.%s" % f, s)
for name in methods:
    s = re.sub(r"\bself\.%s\(" % name, "self.core.%s(" % name, s)
    s = re.sub(r"\bSelf::%s\(" % name, "%s::%s(" % (CARRIER, name), s)
s = s.replace("self.core.handle_append_entries_request(req, tx)",
              "self.core.handle_append_entries_request(req, tx, vstd::prelude::Ghost::assume_new())")
s = s.replace("use crate::core::ApplyResult;", "")
s += "\n/// [O6 fork] the port's `ApplyResult` (lifted with the carrier)\npub(crate) use crate::ports::openraft::core::ApplyResult;\n"
open(p, "w").write(s)

# Raft::new builds the carrier
p = os.path.join(F, "raft/mod.rs")
s = open(p).read()
pat = re.compile(r"""                    id: id\.clone\(\),
                    config: config\.clone\(\),
                    runtime_config: runtime_config\.clone\(\),
(?P<a>(?:.*\n)*?)                    engine,
(?P<b>(?:.*\n)*?)                    pending_reads: PendingReadQueue::default\(\),
                    pending_read_deadline_notifier: PendingReadDeadlineNotifier::spawn\(tx_notify\.clone\(\)\),
""")
m = pat.search(s)
assert m, "RaftCore literal"
cr = re.search(r"client_responders: ([^\n]*),\n", m.group("b")).group(1)
rest_b = re.sub(r"\s*// initially[^\n]*\n", "\n", m.group("b"))
rest_b = re.sub(r"\s*client_responders: [^\n]*,\n", "\n", rest_b)
new = (f"""                    core: {CARRIER} {{
                        id: id.clone(),
                        config: config.clone(),
                        runtime_config: runtime_config.clone(),
                        engine,
                        client_responders: {cr},
                        pending_reads: PendingReadQueue::default(),
                        pending_read_deadline_notifier: PendingReadDeadlineNotifier::spawn(tx_notify.clone()),
                        runtime_stats: Default::default(),
                        metrics_recorder: None,
                        // [O10-15] the lifted `broadcast_heartbeat`'s handle: a stand-in; the fork keeps RaftCore's own
                        // `broadcast_heartbeat` and `heartbeat_handle` (the method is not in `LIFTS`)
                        heartbeat_handle: crate::ports::openraft::core::heartbeat::HeartbeatWorkersHandle::new_host(),
                    }},
""" + m.group("a") + rest_b)
s = s[:m.start()] + new + s[m.end():]
open(p, "w").write(s)
print(f"fork core: {n_drop} lifted items removed from raft_core.rs; RaftCore holds the carrier")
