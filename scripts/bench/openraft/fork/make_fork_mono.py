#!/usr/bin/env python3
"""[O6 fork] The fork's monomorphization rule (make_fork.py step 3), shared with make_bench.py: drop the type
configuration `C` from generic argument lists, and the state machine `SM` only from the port's own types
(the port erased it there; openraft's runtime stays generic over it)."""
import os, re, sys

G = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(G, "../../../../scripts"))
import port_seed_openraft as seed  # noqa: E402

PORT_SM_HEADS = {"Command", "CommandScheduler", "Engine", "EngineOutput", "FollowingHandler", "LeaderHandler",
                 "LogHandler", "ReplicationHandler", "SmSnapshotOf", "SnapshotDataOf", "SnapshotHandler",
                 "VoteHandler"}
C_ONLY = re.compile(r"^\s*C\s*(:\s*RaftTypeConfig\b.*)?$")
SM_ELEM = re.compile(r"^\s*SM\s*(=\s*\(\)|:\s*RaftStateMachine\b.*)?$")

def mono_rt(s):
    out = s; i = 0
    while True:
        k = out.find("<", i)
        if k < 0:
            break
        prev = out[k - 1] if k > 0 else " "
        if not (prev.isalnum() or prev == "_" or out[max(0, k - 2):k] == "::"):
            i = k + 1; continue
        j = seed._matching_gt(out, k)
        if j < 0:
            i = k + 1; continue
        head = re.search(r"([A-Za-z_][A-Za-z_0-9]*)(::)?$", out[:k])
        head = head.group(1) if head else ""
        inner = mono_rt(out[k + 1:j])
        parts = seed._split_top(inner)
        alias = re.search(r"[A-Za-z]Of(::)?$", out[:k]) is not None
        kept = [q for q in parts if not C_ONLY.match(q) and not (alias and q.strip() == "Self")
                and not (head in PORT_SM_HEADS and SM_ELEM.match(q))]
        if len(kept) != len(parts):
            if not kept and out[:k].endswith("PhantomData"):
                kept = ["()"]
            if not kept:
                pre = out[:k]
                if pre.endswith("::"):
                    pre = pre[:-2]
                out = pre + out[j + 1:]
                i = len(pre)
            else:
                ni = ", ".join(q.strip() for q in kept)
                out = out[:k + 1] + ni + out[j:]
                i = k + 1 + len(ni) + 1
        else:
            if inner != out[k + 1:j]:
                out = out[:k + 1] + inner + out[j:]
            i = k + 1 + len(inner) + 1
    return out

