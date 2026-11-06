#!/usr/bin/env python3
"""diff-1 ledger tool for the quinn-proto port (docs/ghost-log/quinn/port-audit.md §4.1; the paper's retention
figure, docs/ghost-log/paper/numbers/README.md): compare each ported file with the part of its quinn-proto original
that the port carries, as scripts/port_seed_quinn.py defines it (whole files minus their test modules; the listed
line ranges of the partial files). Same rule as scripts/port_diff_smoltcp.py: a carried line counts as verbatim when
it appears unchanged and in order in the port (a difflib match); `verbatim%` is 1 - removed / carried. Lines the
port adds (specifications, proofs, ghost code, comments) do not lower the share. The port's own files (mod.rs,
shims.rs, support_specs.rs, ...) have no original and are not listed. Test-only items outside the test module
(`#[cfg(test)]` helpers) are carried, as the seed carries them.

  scripts/port_diff_quinn.py                         # per-file table
  scripts/port_diff_quinn.py connection/recv.rs      # unified diff for one file
"""
import difflib, os, sys, importlib.util
H = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("seed", os.path.join(H, "port_seed_quinn.py"))
seed = importlib.util.module_from_spec(spec); spec.loader.exec_module(seed)

def carried(src):
    """The original lines the port carries (before any rewrite)."""
    for s, d in list(seed.CORE.items()) + list(seed.SUPPORT.items()):
        if s == src:
            return seed.strip_tests(open(os.path.join(seed.ORIG, s)).read()).rstrip("\n").split("\n")
    for s, d, head, ranges in seed.PARTS:
        if s == src:
            lines = open(os.path.join(seed.ORIG, s)).read().split("\n")
            out = []
            for first, last, _ in ranges:
                out += lines[first - 1:last]
            return out
    raise KeyError(src)

def port_of(src):
    for s, d in list(seed.CORE.items()) + list(seed.SUPPORT.items()):
        if s == src: return d
    for s, d, _, _ in seed.PARTS:
        if s == src: return d

def port_lines(dst):
    lines = open(os.path.join(seed.PORT, dst)).read().split("\n")
    while lines and (lines[0].startswith("//!") or lines[0].startswith("// [port, seeded]") or lines[0] == ""):
        lines.pop(0)
    while lines and lines[-1] == "":
        lines.pop()
    return lines

def stats(src):
    orig, port = carried(src), port_lines(port_of(src))
    sm = difflib.SequenceMatcher(a=orig, b=port, autojunk=False)
    same = sum(b.size for b in sm.get_matching_blocks())
    return len(orig), len(port), len(port) - same, len(orig) - same

SRCS = list(seed.CORE) + list(seed.SUPPORT) + [s for s, _, _, _ in seed.PARTS]
if len(sys.argv) > 1:
    src = sys.argv[1]
    sys.stdout.writelines(difflib.unified_diff([l + "\n" for l in carried(src)], [l + "\n" for l in port_lines(port_of(src))],
                                               "orig/" + src, "port/" + port_of(src)))
    sys.exit(0)
print(f"{'file':34} {'carried':>8} {'port':>6} {'added':>6} {'removed':>8} {'verbatim%':>9}")
tc = tr = 0
core_c = core_r = 0
for src in SRCS:
    c, p, a, r = stats(src)
    tc += c; tr += r
    if src in seed.CORE: core_c += c; core_r += r
    print(f"{src:34} {c:8} {p:6} {a:6} {r:8} {100 * (1 - r / c):8.1f}%")
print(f"{'core (the seven files)':34} {core_c:8} {'':6} {'':6} {core_r:8} {100 * (1 - core_r / core_c):8.1f}%")
print(f"{'total':34} {tc:8} {'':6} {'':6} {tr:8} {100 * (1 - tr / tc):8.1f}%")
