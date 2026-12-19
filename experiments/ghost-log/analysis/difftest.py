#!/usr/bin/env python3
"""THE differential test: a guard transcribed from the source, checked against
the real trace. This is the one that found the 25% unsoundness.

    python3 difftest.py /tmp/ir.jsonl

Code (raft.rs:1540):

    let can_vote = (self.vote == m.from)
        || (self.vote == INVALID_ID && self.leader_id == INVALID_ID)
        || (m.get_msg_type() == MsgRequestPreVote && m.term > self.term);
    if can_vote && self.raft_log.is_up_to_date(..) && (..) { GRANT }

Under our marking, is_up_to_date/last_index/priority are unmarked, so those
conjuncts are dropped. The statically extractable guard is exactly `can_vote`,
an over-approximation.

Soundness requires every observed GRANT to satisfy the guard. Measured:

    evaluated on the action's ENTRY state:  271/362   -> 91 unsound (25.1%)
    evaluated on the action's EXIT  state:  362/362   -> sound

Root cause: `step()` runs become_follower() -> reset(), which zeroes
vote/leader_id, about seventy-five lines *before* can_vote is evaluated. The
guard reads mid-action state.

The exit-state result only confirms the diagnosis; it is not the fix. The fix
is either symbolic execution with substitution (see ../extractor) or writing the
annotation in situ (see collect_annotations.py) -- both reach 0%.
"""
import json
import sys
from collections import Counter

recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
INVALID_ID = 0


def can_vote(state, m):
    return (
        state["vote"] == m["from"]
        or (state["vote"] == INVALID_ID and state["leader_id"] == INVALID_ID)
        or (m["type"] == "MsgRequestPreVote" and m["term"] > state["term"])
    )


vote_msgs = [r for r in recs if r["in"]["type"] in ("MsgRequestVote", "MsgRequestPreVote")]
grants = [
    r for r in vote_msgs if any(s["type"].endswith("VoteResponse") and not s["reject"] for s in r["sent"])
]

print("=" * 70)
print("F. does the transcribed guard cover every observed grant?")
print("=" * 70)
print(f"   vote-type messages: {len(vote_msgs)}, of which grants: {len(grants)}\n")

for label, st in [
    ("evaluated on the ENTRY state (pre)", "pre"),
    ("evaluated on the EXIT state (post)", "post"),
]:
    ok = sum(1 for r in grants if can_vote(r[st], r["in"]))
    bad = len(grants) - ok
    verdict = "SOUND" if bad == 0 else f"UNSOUND: {bad} grants violate the guard"
    print(f"   {label:38s} {ok:4d}/{len(grants)}   {verdict}")

fails = [r for r in grants if not can_vote(r["pre"], r["in"])]
if fails:
    print()
    print("   diagnosis (entry-state failures):")
    c = Counter()
    for r in fails:
        c[
            (
                r["in"]["term"] > r["pre"]["term"],
                r["pre"]["vote"],
                r["pre"]["leader_id"] != 0,
            )
        ] += 1
    for (higher, pv, had_leader), n in c.most_common(5):
        print(f"     {n:4d}x  m.term>term={higher}  pre.vote={pv}  pre.leader_id!=0={had_leader}")
    print()
    print("   -> step() already ran become_follower(m.term, INVALID_ID) because")
    print("      m.term > term, zeroing vote/leader_id. The guard reads the")
    print("      mid-action state, not the entry state.")

print()
print("=" * 70)
print("G. what dropping log-up-to-date costs (how loose the over-approximation is)")
print("=" * 70)
would_grant = [r for r in vote_msgs if can_vote(r["post"], r["in"])]
actually_rejected = [
    r for r in would_grant if any(s["type"].endswith("VoteResponse") and s["reject"] for s in r["sent"])
]
print(f"   grants permitted by the static guard: {len(would_grant)}")
print(
    f"   of which the implementation refused:  {len(actually_rejected)}"
    f"  ({100*len(actually_rejected)/max(1,len(would_grant)):.1f}%)"
)
print("   -> the model admits behaviour the implementation does not: sound, but")
print("      this is the spurious-counterexample budget.")
