#!/usr/bin/env python3
"""Compare complete executable lookup traces with real pinned hash/XOR identities.

This is bounded source-fidelity evidence; Verus proves the port's unbounded
contracts separately. No upstream method body is replaced by this driver.
"""
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys


def csv(values):
    return ",".join(map(str, values)) or "-"


def closest_cases():
    yield "2:1:5,9|n:0:5|n:5:5|s:5:1,8|n:5:5|s:1:0,7|n:5:5|s:0:-|r|n:5:5"
    yield "2:1:3,4,5|n:0:5|s:3:30,31|n:0:5|s:4:0,47|n:0:5|s:0:-|r|n:0:5"
    yield "1:2:4,7|n:0:5|n:0:5|s:7:1|f:4|s:4:0|n:5:0|s:1:-|n:5:0|r"
    yield "3:2:9,7,5|s:7:0|f:47|n:0:0|n:0:0|s:5:1|x|s:7:0|f:9|n:10:0|r"
    seed_sets = [[], [0], [3, 3, 3, 0], [9, 4, 8, 1], list(range(23, -1, -1)), [20] * 20 + [0, 1, 2]]
    for k, alpha, seeds in itertools.product([1, 2, 3, 5, 20, 24], [1, 2, 4, 30], seed_sets):
        parts = [f"{k}:{alpha}:{csv(seeds)}"]
        for peer in range(32):
            parts += [f"n:{peer}:3", f"s:{peer}:{csv([max(0, peer - 1), 47, peer])}", f"f:{peer}", "r"]
        parts += ["n:100:0", "n:100:0", "x", "n:101:0", "s:0:1", "r"]
        yield "|".join(parts)
    rng = random.Random(0x4C083786)
    for _ in range(1200):
        k, alpha = rng.choice([1, 2, 3, 5, 20, 24]), rng.choice([1, 2, 3, 4, 20])
        seeds = [rng.randrange(48) for _ in range(rng.randrange(33))]
        parts, now = [f"{k}:{alpha}:{csv(seeds)}"], 0
        for step in range(80):
            action = rng.randrange(12)
            if action < 5:
                now += rng.choice([0, 0, 1, 5, 20])
                parts.append(f"n:{now}:{rng.choice([0, 1, 5, 50])}")
            elif action < 10:
                peer = rng.choice(seeds) if seeds and rng.randrange(2) else rng.randrange(12)
                discoveries = [rng.randrange(48) for _ in range(rng.randrange(8))]
                parts.append(f"s:{peer}:{csv(discoveries)}")
            elif action == 10:
                parts.append(f"f:{rng.randrange(48)}")
            else:
                parts.append("x" if step > 60 and rng.randrange(4) == 0 else "r")
        parts += [f"n:{now + 100}:0", "r"]
        yield "|".join(parts)


def fixed_cases():
    rng = random.Random(0xF1CED)
    seeds = [[], [1], [1, 1, 1], [1, 2, 1, 3, 2], list(range(31, -1, -1))]
    for alpha, seed in itertools.product([1, 2, 3, 20], seeds):
        actions = [f"{alpha}:{csv(seed)}"]
        for peer in range(32):
            actions += ["n", f"s:{peer}", "n", f"f:{peer}", f"s:{peer}", "r"]
        yield "|".join(actions + ["x", "s:1", "n", "r"])
    for _ in range(500):
        seed = [rng.randrange(12) for _ in range(rng.randrange(30))]
        actions = [f"{rng.choice([1, 2, 3, 20])}:{csv(seed)}"]
        for step in range(80):
            action = rng.randrange(10)
            actions.append("n" if action < 5 else f"s:{rng.randrange(16)}" if action < 8
                           else f"f:{rng.randrange(16)}" if action == 8 else "r")
        yield "|".join(actions + ["x", "n", "r"])


def disjoint_cases():
    # B's owner finishes on A; a different path still awaits B and C.
    for callback in ["s:3:-", "f:3"]:
        yield f"1:2:2,3|n:0:5|n:0:5|n:0:5|s:2:1|n:0:5|n:0:5|{callback}|r"
    rng = random.Random(0xD15A01)
    for trace in closest_cases():
        header, *actions = trace.split("|")
        k, alpha, _ = header.split(":")
        if int(k) > 5 or int(alpha) > 4:
            continue
        expanded = [header]
        for index, action in enumerate(actions):
            expanded.append(action)
            if index % 17 == 16:
                expanded.append("p:" + csv(rng.sample(range(12), rng.randrange(4))))
        expanded += ["p:-", "r"]
        yield "|".join(expanded)


def bucket_cases():
    yield "1 5;i:1:D;i:2:C;t:5;a"
    yield "1 5;i:1:D;i:2:C;t:4;u:1:C;t:5;a"
    yield "1 5;i:1:D;i:2:C;r:1;i:1:D;t:5;a"
    yield "2 5;i:1:D;i:2:C;i:3:C;r:1;t:4;a;t:5;a"
    yield "3 5;i:1:D;i:2:D;i:3:C;i:4:C;r:1;i:5:D;t:5;a"
    rng = random.Random(0xB0C7E7)
    for _ in range(700):
        now, fresh = 0, 1
        actions = [f"{rng.choice([1, 2, 3, 7, 20])} {rng.choice([0, 1, 5, 20])}"]
        for _ in range(100):
            action, status = rng.randrange(20), rng.choice(["C", "D"])
            if action < 7:
                actions.append(f"i:{fresh}:{status}")
                fresh += 1
            elif action < 11:
                actions.append(f"u:{rng.randrange(1, fresh + 1)}:{status}")
            elif action < 14:
                actions.append(f"r:{rng.randrange(1, fresh + 1)}")
            elif action < 16:
                now += rng.choice([0, 1, 5, 20])
                actions.append(f"t:{now}")
            elif action < 18:
                actions.append("a")
            elif action == 18:
                actions.append(f"p:{status}")
            else:
                actions.append("x")
        actions += [f"t:{now + 100}", "a"]
        yield ";".join(actions)


def geometry_cases():
    basis = [1 << bit for bit in range(256)]
    for target in [0, (1 << 256) - 1] + basis:
        residents = basis + [0, target, max(0, target - 1), min((1 << 256) - 1, target + 1)]
        yield " ".join(f"{key:064x}" for key in [target] + residents)
    rng = random.Random(0x256B175)
    for count in [0, 1, 2, 20, 100]:
        for _ in range(30):
            target = rng.getrandbits(256)
            residents = [rng.getrandbits(256) for _ in range(count)]
            yield " ".join(f"{key:064x}" for key in [target] + residents)


def expiry_cases():
    ttls = [0, 1, 999_999_999, 1_000_000_000, 1_999_999_999, 2_000_000_000, 3_000_000_001, 2**64 - 1]
    exponents = [0, 1, 31, 32, 63, 64, 65, 2**32 - 1]
    for ttl, exponent in itertools.product(ttls, exponents):
        yield f"{ttl} {exponent}"


def compare(port, upstream, mode, cases, environment):
    count = snapshots = 0
    iterator = iter(cases)
    while batch := list(itertools.islice(iterator, 64)):
        payload = "\n".join(batch) + "\n"
        expected = subprocess.run([upstream, mode], input=payload, text=True, capture_output=True, check=True).stdout.splitlines()
        actual = subprocess.run([port, mode], input=payload, text=True, capture_output=True, env=environment, check=True).stdout.splitlines()
        assert len(expected) == len(actual) == len(batch), "missing trace output"
        for trace, reference, translated in zip(batch, expected, actual):
            left, right = json.loads(reference), json.loads(translated)
            if isinstance(left, str):
                left, right = left.splitlines(), right.splitlines()
            if left != right:
                for step, (before, after) in enumerate(itertools.zip_longest(left, right)):
                    if before != after:
                        raise AssertionError(f"{mode} mismatch step {step}\ntrace: {trace}\nupstream: {before}\nport: {after}")
            count += 1
            snapshots += len(left)
    print(f"PASS {mode}: {count} complete traces; {snapshots} exact state/result observations")


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: lifecycle.py VERIFIED_PORT ORIGINAL_WITNESS CORRECTED_WITNESS")
    port, upstream, corrected = map(str, map(Path, sys.argv[1:]))
    environment = os.environ.copy()
    environment["KAD_DISTANCES"] = subprocess.check_output([upstream, "--distances"], text=True).strip()
    compare(port, upstream, "--closest-traces", closest_cases(), environment)
    compare(port, upstream, "--fixed-traces", fixed_cases(), environment)
    compare(port, corrected, "--disjoint-traces", disjoint_cases(), environment)
    compare(port, corrected, "--routing-traces", bucket_cases(), environment)
    compare(port, corrected, "--routing-geometry-traces", geometry_cases(), environment)
    compare(port, corrected, "--expiry", expiry_cases(), environment)
    subprocess.run([port, "--records"], env=environment, check=True)
    subprocess.run([port, "--storage"], env=environment, check=True)


if __name__ == "__main__":
    main()
