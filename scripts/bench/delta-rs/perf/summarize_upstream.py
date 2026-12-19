#!/usr/bin/env python3
"""[DL5] Summarize run_upstream.sh output (Divan tables, each line prefixed "<bench> <build> r<rep>"): per bench and
case, the median over repetitions of Divan's median, per build; the ratios fix/pin and fork/fix; and per bench the
geometric mean of the ratios over its cases.
Usage: summarize_upstream.py FILE"""
import math, re, statistics, sys
from collections import defaultdict

UNIT = {"ns": 1e-6, "µs": 1e-3, "us": 1e-3, "ms": 1.0, "s": 1e3}
TIME = re.compile(r"([\d.]+) (ns|µs|us|ms|s)\b")
rows = defaultdict(lambda: defaultdict(list))   # (bench, case) -> build -> [median ms]
failed = []
for line in open(sys.argv[1]):
    p = line.split(" ", 3)
    if len(p) < 4 or p[0] not in ("write", "merge"):
        continue
    bench, build, rep, rest = p
    if "UPSTREAM FAILED" in rest:
        failed.append((bench, build, rep))
        continue
    m = re.search(r'MergeTestCase \{ name: "([^"]+)"', rest) or re.search(r"[├╰]─ ((?:write|rbw)/\S+)", rest)
    if not m:
        continue
    times = TIME.findall(rest)
    if len(times) < 4:
        continue
    median = float(times[2][0]) * UNIT[times[2][1]]
    # merge's suites (insert_only, ...) share case names only within a suite; the name carries the suite already
    rows[(bench, m.group(1))][build].append(median)

def gm(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")

ratios = defaultdict(lambda: ([], []))
print("| Bench | Case | pin (ms) | fix (ms) | fork (ms) | fix / pin | fork / fix | n |")
print("|---|---|---:|---:|---:|---:|---:|---:|")
for (bench, case), b in sorted(rows.items()):
    if not all(k in b for k in ("pin", "fix", "fork")):
        continue
    m = {k: statistics.median(b[k]) for k in ("pin", "fix", "fork")}
    n = min(len(b[k]) for k in b)
    fp, ff = m["fix"] / m["pin"], m["fork"] / m["fix"]
    ratios[bench][0].append(fp); ratios[bench][1].append(ff)
    print(f"| {bench} | {case} | {m['pin']:.1f} | {m['fix']:.1f} | {m['fork']:.1f} | {fp:.3f} | {ff:.3f} | {n} |")
print()
for bench, (fp, ff) in sorted(ratios.items()):
    print(f"{bench}: {len(ff)} cases; geometric mean fix/pin {gm(fp):.3f}, fork/fix {gm(ff):.3f}; "
          f"fork/fix range {min(ff):.3f}-{max(ff):.3f}")
if failed:
    print("FAILED runs:", failed)
