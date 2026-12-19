#!/usr/bin/env python3
"""COUNTEREXAMPLE -- deriving the IR from the trace. This does not work, and the
way it fails is the evidence for why extraction must read the code.

    python3 gen_tla_from_trace.py /tmp/ir.jsonl

Three failures, all visible in the output:

  1. GUARD is absent. Guards are counterfactual ("under what conditions may this
     happen"); no trace contains that information. The STATIC_GUARDS table below
     is hand-transcribed from raft.rs -- the trace contributed nothing.

  2. The trace holds VALUES, the IR needs EXPRESSIONS. The real code is
     `self.term += 1`; the trace only shows 1, 2, 97, 465, 904. Without a rule
     for `term := term + 1` those literals are emitted as constants, so one
     action fragments into many. Measured on MsgRequestVote + MsgHup:

         grouped by delta                    ->     19 actions (but fragmented)
         grouped by assignment, small vocab  -> 10,591 actions (literal blowup)
         grouped by assignment, + two rules  ->     26 actions, 99.8% covered

     One missing rule, a 400x difference. Recovering an expression from values is
     induction, and it is underdetermined -- exactly the objection to learning a
     state machine from behaviours.

  3. A trace cannot distinguish "assigned the same value" from "not assigned",
     so assignments are not recoverable either (see analyze3.py).

Kept in the repo deliberately: the failure is the argument.
"""
import json
import sys
from collections import Counter, defaultdict

recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
FIELDS = [
    ("term", "Int"),
    ("vote", "Int"),
    ("role", "Role"),
    ("leader_id", "Int"),
    ("lead_transferee", "Int"),
    ("pending_conf_index", "Int"),
]
FNAMES = [f for f, _ in FIELDS]
FOCUS = {"MsgRequestVote", "MsgHup", "MsgRequestVoteResponse"}

# Hand-transcribed from raft.rs -- NOT derived from the trace. That is the point.
STATIC_GUARDS = {
    "GrantVote": "(vote = m.from \\/ (vote = 0 /\\ leader_id = 0))"
    "  \\* raft.rs:1540 can_vote; log-up-to-date dropped (unmarked)",
    "RejectVote": "\\* complement of GrantVote; see raft.rs:1546",
}


def assign_expr(field, r):
    v, m, pre = r["post"][field], r["in"], r["pre"]
    if v == pre[field]:
        return None  # UNCHANGED -- but see failure (3): may also be an assignment
    if field == "term" and v == m["term"]:
        return "m.term"
    if field == "vote" and v == m["from"]:
        return "m.from"
    if field == "leader_id" and v == m["from"]:
        return "m.from"
    if field == "role":
        return v
    if v == 0:
        return "0"
    if v == -1:
        return "NULL"
    return str(v)  # <- failure (2): a literal from the trace, not an expression


def sig(r):
    return (
        tuple((f, assign_expr(f, r)) for f in FNAMES),
        tuple(sorted(Counter((s["type"], s["reject"]) for s in r["sent"]).items())),
    )


groups = defaultdict(int)
for r in recs:
    if r["in"]["type"] in FOCUS:
        groups[(r["in"]["type"], sig(r))] += 1


def action_name(mtype, sends):
    if mtype == "MsgRequestVote":
        rej = [rj for (t, rj), _ in sends if t.endswith("VoteResponse")]
        return "GrantVote" if rej == [False] else ("RejectVote" if rej == [True] else "IgnoreVote")
    return {"MsgHup": "Timeout", "MsgRequestVoteResponse": "HandleVoteResp"}.get(mtype, mtype)


print("---- MODULE RaftFromTrace ----")
print("EXTENDS Integers, Sequences, FiniteSets\n")
print('Role == {"Follower", "Candidate", "Leader", "PreCandidate"}')
print("NULL == -1\n")
print("VARIABLES " + ", ".join(FNAMES) + ", msgs\n")

seen = set()
for (mtype, (asg, sends)), n in sorted(groups.items(), key=lambda kv: -kv[1]):
    if n < 5:
        continue  # long tail dropped for readability
    name = action_name(mtype, sends)
    label = name if name not in seen else f"{name}_v{sum(1 for s in seen if s == name)+1}"
    seen.add(name)
    print(f"\\* observed {n} times in the trace")
    print(f"{label}(m) ==")
    print(f'    /\\ m.type = "{mtype}"')
    g = STATIC_GUARDS.get(name)
    print(f"    /\\ {g}" if g else "    /\\ TRUE   \\* GUARD: absent -- see failure (1)")
    for f, e in asg:
        if e is not None:
            val = f'"{e}"' if f == "role" else e
            print(f"    /\\ {f}' = {val}")
    unchanged = [f for f, e in asg if e is None]
    if unchanged:
        print(f"    /\\ UNCHANGED << {', '.join(unchanged)} >>")
    if sends:
        outs = " \\cup ".join(
            '{[type |-> "%s", to |-> m.from, term |-> m.term, reject |-> %s]}'
            % (t, "TRUE" if rj else "FALSE")
            for (t, rj), _ in sends
        )
        print(f"    /\\ msgs' = (msgs \\ {{m}}) \\cup {outs}")
    else:
        print("    /\\ msgs' = msgs \\ {m}")
    print()

print("Next == \\E m \\in msgs :")
for s in seen:
    print(f"    \\/ {s}(m)")
print("\n====")
print()
print("\\* Look for term' = 97 / 465 / 904 above. The real code is self.term += 1.")
print("\\* That is failure (2), and it is why the IR must come from the code.")
