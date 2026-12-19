#!/usr/bin/env python3
"""diff-1 ledger tool for the delta-rs port: compare each ported file with the part of its delta-rs
original that the port carries (the original minus what scripts/port_seed_deltars.py does not carry:
test modules and the parts of transaction/mod.rs outside the commit path).

  scripts/port_diff_deltars.py                  # per-file table: carried, port, added, removed, verbatim%
  scripts/port_diff_deltars.py kernel/transaction/conflict_checker.rs  # unified diff for one file

`removed` counts original lines that do not appear unchanged in the port (import re-anchoring,
feature resolution and every later rewrite); `verbatim%` is 1 - removed/carried. The port's own files
(mod.rs, shims/, kernel/models.rs, protocol.rs) have no original and are not listed.
"""
import difflib, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("seed", os.path.join(os.path.dirname(os.path.abspath(__file__)), "port_seed_deltars.py"))
seed = importlib.util.module_from_spec(spec); spec.loader.exec_module(seed)

def port_lines(rel):
    lines = open(os.path.join(seed.PORT, rel)).read().split("\n")
    # the seed's two header lines (port_seed_deltars.header) and the blank line after them
    while lines and (lines[0].startswith("//! [DL1] Port of") or lines[0].startswith("//! Edits are marked")):
        lines.pop(0)
    if lines and lines[0] == "":
        lines.pop(0)
    while lines and lines[-1] == "":
        lines.pop()
    return lines

def stats(rel):
    orig = seed.carried_lines(rel, {})
    port = port_lines(rel)
    sm = difflib.SequenceMatcher(a=orig, b=port, autojunk=False)
    same = sum(b.size for b in sm.get_matching_blocks())
    return len(orig), len(port), len(port) - same, len(orig) - same

if len(sys.argv) > 1:
    rel = sys.argv[1]
    sys.stdout.writelines(difflib.unified_diff([l + "\n" for l in seed.carried_lines(rel, {})],
        [l + "\n" for l in port_lines(rel)], "orig/" + rel, "port/" + rel))
    sys.exit(0)

print(f"{'file':36} {'carried':>8} {'port':>6} {'added':>6} {'removed':>8} {'verbatim%':>9}")
to = tr = 0
for rel in seed.FILES:
    o, p, a, r = stats(rel)
    to += o; tr += r
    print(f"{rel:36} {o:8} {p:6} {a:6} {r:8} {100 * (o - r) / o:9.1f}")
print(f"{'TOTAL':36} {to:8} {'':6} {'':6} {tr:8} {100 * (to - tr) / to:9.1f}")
