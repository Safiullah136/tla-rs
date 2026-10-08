#!/usr/bin/env python3
"""[fixes] The lifecycle differential for a fixed port (branch libp2p-kad-fixes): like lifecycle_diff.py, but a trace
may differ from the original where a fix changes behaviour. Every trace is run; a differing trace is accepted only if
its first difference is one the fixes explain:
  KAD-10: at a callback, the recorded outcome of one contacted peer is `W` on the original and `S`/`F` on the port,
          everything else equal, and the path owning that peer has finished (mode `F`).
  KAD-08: a geometry trace whose bucket schedule names bucket 0 twice in a row on the original and once on the port,
          whose peers are the original's without the second copy of a bucket-0 peer, population equal.
Any other first difference fails. Usage: lifecycle_diff_fixes.py (after prepare.py --fork DIR and a cargo build in
target/integration-port)."""
import itertools, json, os, subprocess, sys
from pathlib import Path
B = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(B))
import lifecycle

exe = "target/debug/kad-integration-witness"
upstream = str(B / "target/integration" / exe)
port = str(B / "target/integration-port" / exe)
env = dict(os.environ)
env["KAD_DISTANCES"] = subprocess.check_output([upstream, "--distances"], text=True).strip()


def kad10(before, after):
    if not (isinstance(before, dict) and isinstance(after, dict)):
        return False
    if {k: v for k, v in before.items() if k != "contacts"} != {k: v for k, v in after.items() if k != "contacts"}:
        return False
    diffs = [(b, a) for b, a in zip(before["contacts"], after["contacts"]) if b != a]
    if len(before["contacts"]) != len(after["contacts"]) or len(diffs) != 1:
        return False
    (b, a), = diffs
    peer, owner = b[0], b[1]
    return a[:2] == b[:2] and b[2] == "W" and a[2] in ("S", "F") and before["children"][owner]["mode"] == "F"


def geometry(line):
    fields = dict(part.split("=", 1) for part in line.split(";"))
    split = lambda v: v.split(",") if v else []
    return split(fields["order"]), split(fields["peers"]), fields["population"]


def kad08(before, after):
    if not (isinstance(before, str) and isinstance(after, str)):
        return False
    (o0, p0, n0), (o1, p1, n1) = geometry(before), geometry(after)
    twice = [k for k in range(len(o0) - 1) if o0[k] == o0[k + 1] == "0"]
    if n0 != n1 or len(twice) != 1 or o1 != o0[:twice[0]] + o0[twice[0] + 1:]:
        return False
    seen, kept, dropped = set(), [], []
    for peer in p0:
        (dropped if peer in seen else kept).append(peer)
        seen.add(peer)
    return p1 == kept and all(int(peer, 16) == 1 for peer in dropped)  # a bucket-0 peer is at distance one


for mode, cases in [("--closest-traces", lifecycle.closest_cases()), ("--fixed-traces", lifecycle.fixed_cases()),
                    ("--disjoint-traces", lifecycle.disjoint_cases()), ("--routing-traces", lifecycle.bucket_cases()),
                    ("--routing-geometry-traces", lifecycle.geometry_cases()), ("--expiry", lifecycle.expiry_cases())]:
    same = 0
    explained = {"KAD-10": 0, "KAD-08": 0}
    unexplained = []
    it = iter(cases)
    while batch := list(itertools.islice(it, 64)):
        payload = "\n".join(batch) + "\n"
        exp = subprocess.run([upstream, mode], input=payload, text=True, capture_output=True, check=True).stdout.splitlines()
        act = subprocess.run([port, mode], input=payload, text=True, capture_output=True, env=env, check=True).stdout.splitlines()
        assert len(exp) == len(act) == len(batch), "missing trace output"
        for trace, ref, out in zip(batch, exp, act):
            left, right = json.loads(ref), json.loads(out)
            if isinstance(left, str):
                left, right = left.splitlines(), right.splitlines()
            if left == right:
                same += 1
                continue
            step, before, after = next((s, b, a) for s, (b, a) in enumerate(itertools.zip_longest(left, right)) if b != a)
            if mode == "--disjoint-traces" and kad10(before, after):
                explained["KAD-10"] += 1
            elif mode == "--routing-geometry-traces" and kad08(before, after):
                explained["KAD-08"] += 1
            else:
                unexplained.append((trace, step, before, after))
    status = "PASS" if not unexplained else "FAIL"
    fixes = ", ".join(f"{n} by {k}" for k, n in explained.items() if n) or "none"
    print(f"{status} {mode}: {same} traces equal; differing first where a fix changes behaviour: {fixes}; "
          f"{len(unexplained)} unexplained")
    for trace, step, before, after in unexplained[:3]:
        print(f"  trace {trace} step {step}\n  upstream {before}\n  port     {after}")
