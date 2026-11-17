#!/usr/bin/env python3
"""[DL5] The verified port's executable code as plain Rust: drop every verification line of a port file, by the
classifier of the paper's table (scripts/locality/paper_table.py of `paper-numbers`, given as PAPER_TABLE), and
rewrite the remaining Verus syntax (named results, loop labels, the `verus!` wrapper, the clauses and attributes of
trusted items). The executable lines themselves are kept as they are.
Usage: erase.py PAPER_TABLE PORT_FILE > OUT"""
import importlib.util, re, sys

spec = importlib.util.spec_from_file_location("pt", sys.argv[1])
pt = importlib.util.module_from_spec(spec); spec.loader.exec_module(pt)
path = sys.argv[2]
lines = open(path).read().split("\n")
ks = pt.classify_port_file(path, None)
out = []
skip_clause = False
for line, k in zip(lines, ks):
    s = line.strip()
    if k == "proof" and not (s.startswith("use ") and "T9-import" in line):
        continue
    if k == "trusted":
        # a trusted item: keep its code, drop its Verus attributes and clauses
        if s.startswith("#[verifier::"):
            continue
        if s in ("requires", "ensures") or s.startswith("requires ") or s.startswith("ensures "):
            skip_clause = True
            continue
        if skip_clause:
            if s == "{" or s.startswith("{"):
                skip_clause = False
            else:
                continue
    if re.match(r"^\s*verus!\s*\{", line) or re.match(r"^\s*\}\s*//\s*verus!", line):
        continue
    if s.startswith("use vstd::") or s.startswith("broadcast use"):
        continue
    # named results: `-> (r: T)` becomes `-> T`
    line = re.sub(r"->\s*\(\w+:\s*(.+?)\)(\s*(//.*)?)$", r"-> \1\2", line)
    # loop labels of the verifier: `for x in it: e` becomes `for x in e`
    line = re.sub(r"\bfor (\w+|\([^)]*\)) in it: ", r"for \1 in ", line)
    out.append(line)
print("\n".join(out))
