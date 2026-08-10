#!/usr/bin/env python3
"""Design (3): collect the IR from `//@` annotations written in the code, then
validate it against the real trace.

    python3 collect_annotations.py ../raft-rs/src/raft.rs /tmp/ir.jsonl

The collector does very little -- it scans for `//@ action` blocks. No AST, no
symbolic execution. The annotations are written in situ, which is why the guard
comes out right: at the annotation site the state is already what the guard reads.

Validation composes the extracted actions: a trace record for `step()` covers
both StepDown and GrantVote, so the checker applies them in sequence.

Measured (raft-rs @ ad13f3d, 3 actions annotated):
    301 grants, 301 reproduced (100%), 0 unsound, 0 state mismatches
    compare: symbolic execution 0% unsound | hand-transcribed guard 25.1% unsound
"""
import json
import re
import sys


# ---------------------------------------------------------------- 1. collect
def collect(path):
    """Parse both annotation kinds. `action`s may reference `effect`s via `do`."""
    effects, actions, cur, kind = {}, [], None, None
    for lineno, line in enumerate(open(path), 1):
        s = line.strip()
        if not s.startswith("//@"):
            if cur:
                (effects.__setitem__(cur["name"], cur) if kind == "effect" else actions.append(cur))
                cur = None
            continue
        body = s[3:].strip()
        if body.startswith("effect ") or body.startswith("action "):
            kind = body.split()[0]
            head = body.split(None, 1)[1]
            params = re.findall(r"\(([^)]*)\)", head)
            cur = {
                "name": head.split("(")[0].strip(),
                "line": lineno,
                "params": [p.strip() for p in params[0].split(",")] if params and params[0] else [],
                "guard": None,
                "assign": [],
                "do": [],
                "send": [],
            }
        elif cur:
            for k in ("guard", "assign", "do", "send"):
                if body.startswith(k + " "):
                    v = body[len(k):].strip()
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
            sys.exit(f"undeclared effect: {name}")
        sub = dict(zip(eff["params"], args))
        for a in eff["assign"]:
            for p, v in sub.items():
                a = re.sub(rf"\b{re.escape(p)}\b", v, a)
            out.append(a)
    return out


effects, acts = collect(sys.argv[1])
for a in acts:
    a["assign"] = expand(a, effects)
print("=" * 66)
print("1. IR collected straight from the //@ annotations in the code")
print("=" * 66)
for a in acts:
    print(f"\n  ACTION {a['name']}   (raft.rs:{a['line']})")
    print(f"    GUARD  {a['guard']}")
    for x in a["assign"]:
        print(f"    ASSIGN {x}")
    for x in a["send"]:
        print(f"    SEND   {x}")

# ---------------------------------------------------------------- 2. interpreter
FIELDS = ["term", "vote", "role", "leader_id"]


def env_of(state, m):
    e = {f: state[f] for f in FIELDS}
    e.update({"m_term": m["term"], "m_from": m["from"], "m_type": m["type"]})
    return e


def ev_guard(g, state, m):
    if g is None:
        return True
    expr = (
        g.replace("m.term", "m_term")
        .replace("m.from", "m_from")
        .replace("||", " or ")
        .replace("&&", " and ")
    )
    return bool(eval(expr, {}, env_of(state, m)))


def do_assign(assigns, state, m):
    new = dict(state)
    for a in assigns:
        lhs, rhs = [x.strip() for x in a.split(":=")]
        r = rhs.replace("m.term", "m_term").replace("m.from", "m_from")
        new[lhs] = "Follower" if r == "Follower" else eval(r, {}, env_of(state, m))
    return new


# ---------------------------------------------------------------- 3. validate
recs = [json.loads(l) for l in open(sys.argv[2]) if l.strip()]
vote = [r for r in recs if r["in"]["type"] == "MsgRequestVote"]
grants = [
    r for r in vote if any(s["type"] == "MsgRequestVoteResponse" and not s["reject"] for s in r["sent"])
]

by_name = {a["name"]: a for a in acts}
step_down, grant = by_name.get("StepDown"), by_name.get("GrantVote")
if not (step_down and grant):
    sys.exit("StepDown / GrantVote annotations not found -- run instrumentation/apply.py first")

print()
print("=" * 66)
print("2. validation: composed together, do the actions reproduce reality?")
print("=" * 66)
print(f"   validation set: {len(grants)} real grants\n")

unsound = mismatch = ok = 0
examples = []
for r in grants:
    st = {f: r["pre"][f] for f in FIELDS}
    m = r["in"]
    # compose: StepDown (if its guard holds), then GrantVote
    if ev_guard(step_down["guard"], st, m):
        st = do_assign(step_down["assign"], st, m)
    if not ev_guard(grant["guard"], st, m):
        unsound += 1  # the implementation granted, but the IR guard forbids it
        if len(examples) < 2:
            examples.append(("guard blocked it", r, dict(st)))
        continue
    st = do_assign(grant["assign"], st, m)
    if all(st[f] == r["post"][f] for f in FIELDS):
        ok += 1
    else:
        mismatch += 1
        if len(examples) < 2:
            examples.append(("state mismatch", r, dict(st)))

n = len(grants)
print(f"   reproduced (guard admits + post-state matches)  {ok:4d}  ({100*ok/n:.1f}%)")
print(f"   UNSOUND (guard blocked something real)          {unsound:4d}  ({100*unsound/n:.1f}%)")
print(f"   state mismatch (assign is wrong)                {mismatch:4d}  ({100*mismatch/n:.1f}%)")
print()
print("   compare: symbolic execution 0.0% unsound | hand-transcribed guard 25.1%")
if examples:
    print("\n   failures:")
    for why, r, st in examples:
        print(f"     [{why}]")
        print(f"       trace pre : { {f: r['pre'][f] for f in FIELDS} }")
        print(f"       msg       : type={r['in']['type']} from={r['in']['from']} term={r['in']['term']}")
        print(f"       IR says   : {st}")
        print(f"       trace post: { {f: r['post'][f] for f in FIELDS} }")
