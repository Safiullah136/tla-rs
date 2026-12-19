#!/usr/bin/env python3
"""Assemble the IR from all `//@` annotations (expanding `effect`s), then print
it as TLA+.

    python3 assemble.py ../raft-rs/src/raft.rs

Two annotation kinds:

    //@ effect become_follower(t, l)          on a helper -- declares its abstract
    //@   assign term := t; vote := 0; ...    effect once, referenced everywhere

    //@ action StepDown                       at a protocol transition point
    //@   guard  m.term > term
    //@   do     become_follower(m.term, 0)   expands with argument substitution

The `effect` kind fell out of filling in the sites the completeness scan flagged:
without it, become_follower's semantics would be re-transcribed at every call site.

The final step (IR -> TLA+) is pure syntax: assign becomes EXCEPT, unmentioned
fields become UNCHANGED, and the per-node indexing `[self]` plus
`\\E self \\in Servers` are added by the printer -- the annotations are written
from a single-node view, matching the scoping decision in the design doc.

Measured (raft-rs @ ad13f3d): 35 annotation lines -> 7 actions + 5 effects.
"""
import re
import sys


def parse(path):
    effects, actions, cur, kind = {}, [], None, None
    for ln, line in enumerate(open(path), 1):
        s = line.strip()
        if not s.startswith("//@"):
            if cur:
                (effects.__setitem__(cur["name"], cur) if kind == "effect" else actions.append(cur))
                cur = None
            continue
        b = s[3:].strip()
        if b.startswith("effect ") or b.startswith("action "):
            kind = b.split()[0]
            head = b.split(None, 1)[1]
            name = head.split("(")[0].strip()
            params = re.findall(r"\(([^)]*)\)", head)
            cur = {
                "name": name,
                "line": ln,
                "kind": kind,
                "params": [p.strip() for p in params[0].split(",")] if params and params[0] else [],
                "guard": None,
                "assign": [],
                "do": [],
                "send": [],
            }
        elif cur:
            for k in ("guard", "assign", "do", "send"):
                if b.startswith(k + " "):
                    v = b[len(k):].strip()
                    if k == "guard":
                        cur["guard"] = v
                    elif k == "assign":
                        cur["assign"] += [a.strip() for a in v.split(";") if a.strip()]
                    else:
                        cur[k].append(v)
    if cur:
        (effects.__setitem__(cur["name"], cur) if kind == "effect" else actions.append(cur))
    return effects, actions


def expand(act, effects):
    """Expand `do effect(args)` into assignments, substituting arguments."""
    out = list(act["assign"])
    for d in act["do"]:
        name = d.split("(")[0].strip()
        args = [a.strip() for a in re.findall(r"\(([^)]*)\)", d)[0].split(",")] if "(" in d else []
        eff = effects.get(name)
        if not eff:
            out.append(f"<<undeclared effect: {name}>>")
            continue
        sub = dict(zip(eff["params"], args))
        for a in eff["assign"]:
            for p, v in sub.items():
                a = re.sub(rf"\b{re.escape(p)}\b", v, a)
            out.append(a)
    return out


effects, actions = parse(sys.argv[1])

print("=" * 68)
print(f"assembled IR: {len(actions)} actions, {len(effects)} effects")
print("=" * 68)
for a in actions:
    print(f"\nACTION {a['name']}                          \\* raft.rs:{a['line']}")
    print(f"  GUARD   {a['guard'] or 'TRUE'}")
    for x in expand(a, effects):
        print(f"  ASSIGN  {x}")
    for s in a["send"]:
        print(f"  SEND    {s}")

print()
print("=" * 68)
print("the same IR printed as TLA+")
print("=" * 68)
print(
    """
---- MODULE RaftElection ----
EXTENDS Integers, FiniteSets
CONSTANT Servers, NULL
Role == {"Follower", "Candidate", "PreCandidate", "Leader"}
VARIABLES term, vote, role, leader_id, msgs
vars == << term, vote, role, leader_id, msgs >>

Init == /\\ term = [s \\in Servers |-> 0]         /\\ vote = [s \\in Servers |-> 0]
        /\\ role = [s \\in Servers |-> "Follower"] /\\ leader_id = [s \\in Servers |-> 0]
        /\\ msgs = {}
"""
)

FIELDS = ["term", "vote", "role", "leader_id"]
ROLES = ("Follower", "Candidate", "PreCandidate", "Leader")


def tla_expr(e):
    return (
        e.replace("==", "=")
        .replace("!=", "#")
        .replace("||", "\\/")
        .replace("&&", "/\\")
        .replace("self_id", "self")
    )


for a in actions:
    print(f"{a['name']}(self, m) ==")
    print(f"    /\\ {tla_expr(a['guard']) if a['guard'] else 'TRUE'}")
    for x in expand(a, effects):
        lhs, rhs = [t.strip() for t in x.split(":=")]
        rhs = tla_expr(rhs)
        rhs = f'"{rhs}"' if rhs in ROLES else rhs
        print(f"    /\\ {lhs}' = [{lhs} EXCEPT ![self] = {rhs}]")
    touched = {x.split(":=")[0].strip() for x in expand(a, effects)}
    unch = [f for f in FIELDS if f not in touched]
    if unch:
        print(f"    /\\ UNCHANGED << {', '.join(unch)} >>")
    print("    /\\ msgs' = " + ("msgs \\cup {..}" if a["send"] else "msgs"))
    print()

print("Next == \\E self \\in Servers, m \\in msgs :")
for a in actions:
    print(f"    \\/ {a['name']}(self, m)")
print("\n====")
