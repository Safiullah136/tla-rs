#!/usr/bin/env python3
"""Compare each port scan with the genuine pinned upstream scan, field for field.

Exhaustive small snapshots include impossible-by-construction states deliberately:
the verified scan contract accepts any consistent waiting count. This is bounded
fidelity evidence, not a reachability proof or a replacement for Verus.
"""
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys


def scenarios():
    states = ("N", "U", "S", "F", "W:9", "W:10", "W:11")
    for size in range(5):
        for peers in itertools.product(states, repeat=size):
            for k, alpha in ((1, 1), (1, 3), (3, 1), (2, 2)):
                for mode in ("iterating", "stalled", "finished"):
                    for timeout in (0, 5):
                        yield f"{k} {alpha} {mode} 10 {timeout} {','.join(peers) or '-'}"
    rng = random.Random(4932)
    # Larger candidates, k=20, all-success/all-failed prefixes, and counts beyond
    # alpha exercise the abstraction outside the exhaustive four-peer bound.
    for _ in range(1000):
        peers = [rng.choice(states) for _ in range(rng.randrange(5, 65))]
        k, alpha = rng.choice((1, 3, 20, 64)), rng.choice((1, 3, 20, 64))
        mode = rng.choice(("iterating", "stalled", "finished"))
        yield f"{k} {alpha} {mode} 10 5 {','.join(peers)}"
    for peers in (["S"] * 64, ["F"] * 64, ["U"] * 64, ["W:11"] + ["S"] * 63):
        yield f"20 3 iterating 10 5 {','.join(peers)}"


def execute(binary, inputs):
    result = subprocess.run([str(Path(binary).resolve()), "--snapshots"],
                            input="\n".join(inputs) + "\n", text=True,
                            stdout=subprocess.PIPE, check=True)
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    if len(rows) != len(inputs):
        raise AssertionError(f"{binary}: expected {len(inputs)} rows, got {len(rows)}")
    return rows


def main():
    port, upstream = sys.argv[1:]
    inputs = list(scenarios())
    actual = execute(port, inputs)
    reference = execute(upstream, inputs)
    outcomes = set()
    for case, left, right in zip(inputs, actual, reference):
        if left != right:
            raise AssertionError(f"scan mismatch for {case}\nport={left}\nupstream={right}")
        outcomes.add(left["poll"].split(":")[0])
    assert outcomes == {"contact", "waiting", "at_capacity", "finished"}, outcomes
    print(f"PASS differential: {len(inputs)} snapshots; exact poll/rank, peer states/deadlines, waiting count and mode")


if __name__ == "__main__":
    main()
