#!/usr/bin/env python3
"""Is the marked state enough to determine behaviour?

    python3 analyze_ir.py /tmp/ir.jsonl

Measured on tikv/raft-rs @ ad13f3d (200 harness tests, 62,373 records):
  24,290 distinct (input, pre-state) groups
  23,780 fully deterministic (97.9%)
     468 non-deterministic only in output messages (1.9%)
      42 non-deterministic in state (0.2%)
Residual non-determinism concentrates in MsgAppendResponse -- the log/progress
state deliberately left unmarked.
"""
import json
import sys
from collections import Counter, defaultdict

recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
print(f"IR records: {len(recs)}\n")

FIELDS = ["term", "vote", "role", "leader_id", "lead_transferee", "pending_conf_index"]

# ---------- 1. message types --------------------------------------------
print("=" * 66)
print("1. incoming message types")
print("=" * 66)
for t, c in Counter(r["in"]["type"] for r in recs).most_common():
    print(f"   {t:28s} {c:7d}")


# ---------- 2. candidate actions = (msg_type, delta pattern) -------------
def delta(r):
    return tuple(f for f in FIELDS if r["pre"][f] != r["post"][f])


def sent_sig(r):
    return tuple(sorted(Counter(s["type"] for s in r["sent"]).items()))


print()
print("=" * 66)
print("2. candidate actions = (msg type, fields changed, messages sent)")
print("=" * 66)
actions = Counter((r["in"]["type"], delta(r), sent_sig(r)) for r in recs)
print(f"   distinct combinations: {len(actions)}")
print(
    "   of which 'no state change and no message' (= stuttering): "
    f"{sum(c for (t, d, s), c in actions.items() if not d and not s)}"
)
print()
print("   top 20:")
for (t, d, s), c in actions.most_common(20):
    ds = ",".join(d) if d else "-"
    ss = ",".join(f"{k}x{v}" for k, v in s) if s else "-"
    print(f"   {c:6d}  {t:26s} d[{ds:38s}] out[{ss}]")

# ---------- 3. THE KEY TEST: determinism ---------------------------------
print()
print("=" * 66)
print("3. determinism: do marked state + message determine the post-state?")
print("=" * 66)

MSG_KEYS = ["type", "from", "term", "log_term", "index", "commit", "reject", "entries"]


def key_full(r):
    return (tuple(r["in"][k] for k in MSG_KEYS), tuple(r["pre"][f] for f in FIELDS))


def outcome(r):
    return (tuple(r["post"][f] for f in FIELDS), sent_sig(r))


groups = defaultdict(set)
gcount = Counter()
for r in recs:
    groups[key_full(r)].add(outcome(r))
    gcount[key_full(r)] += 1

nondet = {k: v for k, v in groups.items() if len(v) > 1}
det_recs = sum(gcount[k] for k in groups if len(groups[k]) == 1)
nondet_recs = sum(gcount[k] for k in nondet)

print(f"   distinct (input, pre-state) groups:  {len(groups)}")
print(
    f"   post-state unique (deterministic):    {len(groups)-len(nondet)}"
    f"  ({100*(len(groups)-len(nondet))/len(groups):.1f}%)"
)
print(
    f"   post-state not unique (hidden state): {len(nondet)}"
    f"  ({100*len(nondet)/len(groups):.1f}%)"
)
print()
print(
    f"   weighted by record count: deterministic {det_recs} ({100*det_recs/len(recs):.1f}%), "
    f"non-deterministic {nondet_recs} ({100*nondet_recs/len(recs):.1f}%)"
)

print()
print("   non-determinism by message type:")
nd_by_type = Counter(k[0][0] for k in nondet)
tot_by_type = Counter(k[0][0] for k in groups)
for t in sorted(tot_by_type, key=lambda x: -nd_by_type[x]):
    if nd_by_type[t]:
        print(
            f"   {t:28s} {nd_by_type[t]:5d} / {tot_by_type[t]:5d} groups"
            f"  ({100*nd_by_type[t]/tot_by_type[t]:.0f}%)"
        )

# ---------- 4. concrete non-determinism examples -------------------------
print()
print("=" * 66)
print("4. concrete examples (same input + pre-state, different outcome)")
print("=" * 66)
for i, (k, outs) in enumerate(sorted(nondet.items(), key=lambda kv: -gcount[kv[0]])[:3]):
    msg, pre = k
    print(f"\n   [{i+1}] occurred {gcount[k]} times")
    print(f"       input: {dict(zip(MSG_KEYS, msg))}")
    print(f"       pre:   {dict(zip(FIELDS, pre))}")
    for j, (post, s) in enumerate(sorted(outs, key=str)):
        ss = ",".join(f"{a}x{b}" for a, b in s) if s else "-"
        chg = {f: v for f, v, p in zip(FIELDS, post, pre) if v != p}
        print(f"       outcome {j+1}: d={chg if chg else '{}'}  out=[{ss}]")
