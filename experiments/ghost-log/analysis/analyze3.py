#!/usr/bin/env python3
"""Delta vs assignment -- the key design lesson.

    python3 analyze3.py /tmp/ir.jsonl

A trace shows a field change only when the value actually differs, so grouping
grant-vote occurrences by *which fields changed* fragments one action into 11.
Grouping by *assignment* collapses them to 2. The code says
`self.role = Follower` unconditionally; the trace cannot see that when the role
was already Follower.

This is why the IR must be extracted from the code, not from the trace.

Part E then quantifies what dropping the unmarked log check costs: 5 guard
signatures where the marked state cannot separate grant from reject.
"""
import json
import sys
from collections import Counter

recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
FIELDS = ["term", "vote", "role", "leader_id", "lead_transferee", "pending_conf_index"]

rv = [r for r in recs if r["in"]["type"] == "MsgRequestVote"]
grant = [
    r for r in rv if any(s["type"] == "MsgRequestVoteResponse" and not s["reject"] for s in r["sent"])
]
rej = [
    r for r in rv if any(s["type"] == "MsgRequestVoteResponse" and s["reject"] for s in r["sent"])
]

print("=" * 70)
print("D. delta vs assignment: how many fake actions does delta produce?")
print("=" * 70)
d_buckets = Counter(tuple(f for f in FIELDS if r["pre"][f] != r["post"][f]) for r in grant)
print(f"   grants: {len(grant)}")
print(f"   grouped by DELTA      -> {len(d_buckets)} distinct patterns (looks like {len(d_buckets)} actions)")


def assign_sig(r):
    """Express post symbolically: as a message field, a constant, or unchanged."""
    m, post = r["in"], r["post"]
    sig = []
    for f in FIELDS:
        v = post[f]
        if f == "term":
            sig.append("term:=m.term" if v == m["term"] else f"term:={v}")
        elif f == "vote":
            sig.append("vote:=m.from" if v == m["from"] else ("vote:=0" if v == 0 else f"vote:={v}"))
        elif f == "role":
            sig.append(f"role:={v}")
        elif f == "leader_id":
            sig.append("leader:=0" if v == 0 else f"leader:={v}")
        elif f == "lead_transferee":
            sig.append("xfer:=None" if v == -1 else f"xfer:={v}")
        else:
            sig.append("pci:=unchanged" if v == r["pre"][f] else f"pci:={v}")
    return tuple(sig)


a_buckets = Counter(assign_sig(r) for r in grant)
print(f"   grouped by ASSIGNMENT -> {len(a_buckets)} distinct patterns")
print()
for sig, n in a_buckets.most_common():
    print(f"   {n:5d}x  {' ; '.join(sig)}")

print()
print("=" * 70)
print("E. grant vs reject: can the marked state tell them apart?")
print("=" * 70)


def gkey(r):
    return (
        "m.term>term"
        if r["in"]["term"] > r["pre"]["term"]
        else "m.term=term"
        if r["in"]["term"] == r["pre"]["term"]
        else "m.term<term",
        "vote=0"
        if r["pre"]["vote"] == 0
        else "vote=m.from"
        if r["pre"]["vote"] == r["in"]["from"]
        else "vote!=m.from",
        r["pre"]["role"],
    )


gc, rc = Counter(gkey(r) for r in grant), Counter(gkey(r) for r in rej)
overlap = set(gc) & set(rc)
print(f"   guard signatures for grant: {len(gc)}   for reject: {len(rc)}   OVERLAP: {len(overlap)}")
print()
print("   overlapping (marked state cannot separate -- needs the unmarked log):")
for k in sorted(overlap, key=lambda k: -(gc[k] + rc[k])):
    print(f"     {k[0]:14s} & {k[1]:12s} & role={k[2]:12s}  ->  grant {gc[k]:4d} / reject {rc[k]:4d}")
print()
print("   ^ the cost of leaving raft_log unmarked: log-up-to-date must be dropped")
print("     from the guard, so the model permits votes the implementation refuses")
print("     -- an over-approximation: sound, but looser.")
