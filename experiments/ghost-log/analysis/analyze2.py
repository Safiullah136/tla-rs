#!/usr/bin/env python3
"""Is the non-determinism in the STATE or only in the OUTPUT?
And: is the marked-field choice adequate for election safety?

    python3 analyze2.py /tmp/ir.jsonl

Measured (raft-rs @ ad13f3d):
  fully deterministic          23,780 / 24,290  (97.9%)
  only output non-deterministic   468 / 24,290  ( 1.9%)
  state non-deterministic          42 / 24,290  ( 0.2%)
  election messages: post-state unique 99.8%, state+output unique 99.3%

If only the output varies, the transition relation over the marked state is
still deterministic -- abstracting sends to "to some subset" keeps the model usable.
"""
import json
import sys
from collections import Counter, defaultdict

recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
FIELDS = ["term", "vote", "role", "leader_id", "lead_transferee", "pending_conf_index"]
MSG_KEYS = ["type", "from", "term", "log_term", "index", "commit", "reject", "entries"]


def key(r):
    return (tuple(r["in"][k] for k in MSG_KEYS), tuple(r["pre"][f] for f in FIELDS))


def post_state(r):
    return tuple(r["post"][f] for f in FIELDS)


def sent_sig(r):
    return tuple(sorted(Counter(s["type"] for s in r["sent"]).items()))


print("=" * 70)
print("A. is the non-determinism in the state, or only in the sent messages?")
print("=" * 70)
g_state, g_sent, cnt = defaultdict(set), defaultdict(set), Counter()
for r in recs:
    k = key(r)
    g_state[k].add(post_state(r))
    g_sent[k].add(sent_sig(r))
    cnt[k] += 1

both = [k for k in g_state if len(g_state[k]) > 1 and len(g_sent[k]) > 1]
only_sent = [k for k in g_state if len(g_state[k]) == 1 and len(g_sent[k]) > 1]
only_state = [k for k in g_state if len(g_state[k]) > 1 and len(g_sent[k]) == 1]
det = [k for k in g_state if len(g_state[k]) == 1 and len(g_sent[k]) == 1]

tot = len(g_state)
print(f"   fully deterministic (state + output):  {len(det):6d} / {tot}  ({100*len(det)/tot:.1f}%)")
print(f"   only output non-deterministic:         {len(only_sent):6d} / {tot}  ({100*len(only_sent)/tot:.1f}%)")
print(
    f"   state non-deterministic:               {len(only_state)+len(both):6d} / {tot}  "
    f"({100*(len(only_state)+len(both))/tot:.1f}%)"
)

print()
print("=" * 70)
print("B. election-related messages only (what Election Safety depends on)")
print("=" * 70)
ELECTION = {
    "MsgHup",
    "MsgRequestVote",
    "MsgRequestVoteResponse",
    "MsgRequestPreVote",
    "MsgRequestPreVoteResponse",
    "MsgTimeoutNow",
}
e = [r for r in recs if r["in"]["type"] in ELECTION]
ge_state, ge_sent = defaultdict(set), defaultdict(set)
for r in e:
    ge_state[key(r)].add(post_state(r))
    ge_sent[key(r)].add(sent_sig(r))
tot_e = len(ge_state)
det_e = sum(1 for k in ge_state if len(ge_state[k]) == 1)
det_both_e = sum(1 for k in ge_state if len(ge_state[k]) == 1 and len(ge_sent[k]) == 1)
print(f"   election records: {len(e)}   distinct (input, pre) groups: {tot_e}")
print(f"   post-state unique:      {det_e:5d} / {tot_e}  ({100*det_e/tot_e:.1f}%)")
print(f"   state + output unique:  {det_both_e:5d} / {tot_e}  ({100*det_both_e/tot_e:.1f}%)")

print()
print("=" * 70)
print("C. MsgRequestVote decomposition -- what static extraction should produce")
print("=" * 70)
rv = [r for r in recs if r["in"]["type"] == "MsgRequestVote"]
buckets = defaultdict(list)
for r in rv:
    d = tuple(f for f in FIELDS if r["pre"][f] != r["post"][f])
    rej = [s["reject"] for s in r["sent"] if s["type"] == "MsgRequestVoteResponse"]
    buckets[(d, tuple(rej))].append(r)
for (d, rej), rs in sorted(buckets.items(), key=lambda kv: -len(kv[1])):
    label = "GRANT" if rej == (False,) else ("REJECT" if rej == (True,) else "no response")
    print(f"\n   -- {label}: {len(rs)}x   d={list(d) if d else 'none'}  reject={list(rej)}")
    conds = Counter()
    for r in rs:
        mt, pt, pv = r["in"]["term"], r["pre"]["term"], r["pre"]["vote"]
        c = "m.term>term" if mt > pt else "m.term=term" if mt == pt else "m.term<term"
        v = "vote=0" if pv == 0 else "vote=m.from" if pv == r["in"]["from"] else "vote!=m.from"
        conds[(c, v, r["pre"]["role"])] += 1
    for (c, v, role), n in conds.most_common(6):
        print(f"        {n:5d}x  {c:14s} & {v:12s} & role={role}")
