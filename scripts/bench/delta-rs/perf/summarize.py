#!/usr/bin/env python3
"""[DL5] Summarize run_matrix.sh / run_lag.sh / run_checker.sh output: per configuration and build, the median over repetitions, and
the ratios fix/pin (the fixes) and fork/fix (verification).
Usage: summarize.py FILE..."""
import re, statistics, sys
from collections import defaultdict

rows = defaultdict(lambda: defaultdict(list))
for path in sys.argv[1:]:
    for line in open(path):
        p = line.split()
        if len(p) < 4 or p[3] not in ("BENCH", "LAG", "CHK"):
            continue
        cfg, build = p[0], p[1]
        kv = dict(re.findall(r"(\w+)=([\d.]+)", line))
        if p[3] == "BENCH":
            attempts = int(kv["writers"]) * int(kv["commits"]) + int(kv["retries"])
            rows[cfg][build].append(dict(metric=float(kv["wall_ms"]), per_attempt=float(kv["wall_ms"]) * 1e3 / attempts,
                                         retries=int(kv["retries"]), p50=int(kv["p50_us"])))
        elif p[3] == "LAG":
            rows[cfg][build].append(dict(metric=float(kv["mean_us"]), p50=int(kv["p50_us"])))
        else:
            rows[cfg][build].append(dict(metric=float(kv["median_ns"]) / 1e3))

def med(xs, k):
    return statistics.median(x[k] for x in xs)

print("| Config | pin | fix | fork | fix / pin | fork / fix | n |")
print("|---|---:|---:|---:|---:|---:|---:|")
for cfg in sorted(rows):
    b = rows[cfg]
    if not all(k in b for k in ("pin", "fix", "fork")):
        continue
    k = "per_attempt" if "per_attempt" in b["pin"][0] else "metric"
    m = {x: med(b[x], k) for x in ("pin", "fix", "fork")}
    n = min(len(b[x]) for x in b)
    print(f"| {cfg} | {m['pin']:.0f} | {m['fix']:.0f} | {m['fork']:.0f} | {m['fix']/m['pin']:.3f} | {m['fork']/m['fix']:.3f} | {n} |")
print()
print("Contention configurations (M, L): median wall time per attempt (commit or retry), us. Retries (median):")
for cfg in sorted(rows):
    b = rows[cfg]
    if "retries" in b.get("pin", [{}])[0]:
        print(f"  {cfg}: " + ", ".join(f"{x} {statistics.median(r['retries'] for r in b[x]):.0f}" for x in ("pin", "fix", "fork") if x in b))
print("Lag configurations (D): median of the timed commits' mean latency, us.")
print("Checker scenarios (K<n>-<files>): median over repetitions of the median time of one check, us.")
