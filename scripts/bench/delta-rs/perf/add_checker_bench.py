#!/usr/bin/env python3
"""[DL5] Insert the conflict-checker micro-benchmark (checker_bench.rs) into the unit-test module of a delta-rs tree's
`kernel/transaction/conflict_checker.rs`, before the module's closing brace (the file's last line). The same text goes
into the pin, the fix and the fork: their test modules are the original's, so the test uses only the original's API.
Idempotent. Usage: add_checker_bench.py TREE"""
import os, sys

tree = sys.argv[1]
f = os.path.join(tree, "crates/core/src/kernel/transaction/conflict_checker.rs")
src = open(f).read()
if "fn dl5_checker_bench" in src:
    print("already present:", f)
    sys.exit(0)
bench = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "checker_bench.rs")).read()
body = src.rstrip()
assert body.endswith("}"), "the file must end with the test module's closing brace"
open(f, "w").write(body[:-1] + "\n" + bench + "}\n")
print("inserted:", f)
