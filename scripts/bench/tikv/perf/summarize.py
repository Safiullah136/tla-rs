#!/usr/bin/env python3
"""[TiKV perf] Summary of cluster.py's CSVs (docs/ghost-log/tikv/perf.md §6): per configuration, the median of each
build and every other build's ratio to the stock build `b0`, paired by repetition (within a repetition each build ran
the whole grid on the same data, in rotated order), with a bootstrap 95% interval of the median ratio. Ratios are
build / b0 for every metric, so above 1 is more (faster for a throughput, slower for a latency). A difference counts
only when the interval excludes 1. With three repetitions a configuration's interval is wide (about the range of its
three ratios), so the summary also pools each workload's ratios over its thread counts, and every configuration of
an experiment. The raft-rs study's summarize.py, for this CSV.

  summarize.py runs.csv... [--md table.md]
"""
import argparse, csv, random, statistics as st
from collections import defaultdict

METRICS = {
    "YCSB": [("total_ops", "ops/s", "higher"), ("total_p99_us", "p99 us", "lower"), ("errors_incl_stop", "failed ops", "lower")],
    "SB": [("tps", "transactions/s", "higher"), ("lat_p99_ms", "p99 ms", "lower"), ("errors", "ignored errors", "lower")],
}
# TiKV's CPU per unit of work (runs from 2026-11-03's run 3 on, which carry `tikv_cpu_s`): the three nodes' user +
# system CPU over the measured run, per completed go-ycsb operation (`total_count`) or sysbench transaction
# (tps x the SECS-second run).
CPU = ("cpu_us_per_op", "TiKV CPU us per operation", "lower")
SECS = 60
BASE, ORDER = "b0", ["b0", "b1core", "b1", "b2", "b3"]


def boot_ci(xs, n=4000, seed=1):
    if len(xs) < 2:
        return (xs[0], xs[0]) if xs else (float("nan"), float("nan"))
    rnd = random.Random(seed)
    ms = sorted(st.median(rnd.choice(xs) for _ in xs) for _ in range(n))
    return ms[int(0.025 * n)], ms[int(0.975 * n) - 1]


def load(paths):
    by = defaultdict(lambda: defaultdict(dict))  # (exp, config) -> build -> rep -> values
    for path in paths:
        for r in csv.DictReader(open(path)):
            v = dict(zip(r["fields"].split(","), r["values"].split(",")))
            if "tikv_cpu_s" in v:
                ops = float(v["total_count"]) if r["exp"] == "YCSB" else float(v["tps"]) * SECS
                if ops > 0:
                    v[CPU[0]] = "%.3f" % (float(v["tikv_cpu_s"]) * 1e6 / ops)
            by[(r["exp"], r["config"])][r["build"]][int(r["rep"])] = v
    return by


def ratios(d, b, key):
    reps = sorted(set(d.get(BASE, {})) & set(d.get(b, {})))
    return [float(d[b][r][key]) / float(d[BASE][r][key]) for r in reps if float(d[BASE][r][key]) > 0]


def cell(rs, better):
    if not rs:
        return "-"
    lo, hi = boot_ci(rs)
    m = st.median(rs)
    mark = "" if lo <= 1 <= hi else ("**" if (better == "higher") == (lo > 1) else "*")
    return "%s%.3f [%.3f, %.3f]%s" % (mark, m, lo, hi, mark)


def sort_key(k):
    wl, t = k[1].split()
    return (wl, int(t.split("=")[1]))


def main():
    a = argparse.ArgumentParser()
    a.add_argument("csv", nargs="+"); a.add_argument("--md")
    o = a.parse_args()
    by = load(o.csv)
    out = []
    for exp in ("SB", "YCSB"):
        keys = sorted((k for k in by if k[0] == exp), key=sort_key)
        if not keys:
            continue
        builds = [b for b in ORDER if any(b in by[k] for k in keys)]
        others = [b for b in builds if b != BASE]
        for key, lab, better in METRICS[exp] + [CPU]:
            if not all(key in v for k in keys for b in by[k] for v in by[k][b].values()):
                continue   # a CSV without the metric (CPU before run 3)
            ratio_metric = key not in ("errors_incl_stop", "errors")
            out.append("\n### %s, %s (%s is better)\n" % (exp, lab, better))
            out.append("| configuration | " + " | ".join(builds) +
                       ("".join(" | %s / %s [95%% CI]" % (b, BASE) for b in others) if ratio_metric else "") + " | reps |")
            out.append("|---|" + "---:|" * len(builds) + ("---|" * len(others) if ratio_metric else "") + "---:|")
            for k in keys:
                d = by[k]
                meds = ["%.4g" % st.median(float(v[key]) for v in d[b].values()) if d.get(b) else "-" for b in builds]
                cells = [cell(ratios(d, b, key), better) for b in others] if ratio_metric else []
                reps = min(len(d.get(b, {})) for b in builds)
                out.append("| %s | %s | %d |" % (k[1], " | ".join(meds + cells), reps))
            if not ratio_metric:
                continue
            # pooled: every thread count of a workload, then every configuration of the experiment
            for b in others:
                groups = defaultdict(list)
                for k in keys:
                    rs = ratios(by[k], b, key)
                    groups[k[1].split()[0]] += rs
                    groups["all %s configurations" % exp] += rs
                out.append("\nPooled, %s / %s: " % (b, BASE) + "; ".join(
                    "%s %s (n=%d)" % (g, cell(rs, better), len(rs)) for g, rs in groups.items()) + ".")
    out.append("\nMedians over the repetitions; ratios are build / b0 paired by repetition; ** marks a difference in the "
               "build's favour, * in b0's (the interval excludes 1); unmarked: no difference. go-ycsb's failed "
               "operations include about one per thread cancelled when the run is stopped (SIGINT at 60 s).")
    text = "\n".join(out) + "\n"
    print(text)
    if o.md:
        open(o.md, "w").write(text)


if __name__ == "__main__":
    main()
