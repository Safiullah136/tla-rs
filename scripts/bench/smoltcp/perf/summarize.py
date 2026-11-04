#!/usr/bin/env python3
"""[perf] Summary of run_grid.py CSVs (docs/ghost-log/smoltcp/perf.md): per configuration, the median of each build
and the fork / original ratio, paired by repetition (the two builds of one configuration and repetition ran back
to back), with a bootstrap 95% interval of the median ratio. A difference counts only when the interval excludes
1. For S1 it also checks that both builds did the same work: the segments emitted and the checksum of the stream
read agree in every run.

  summarize.py results.csv... [--md table.md]
"""
import argparse, csv, random, statistics as st
from collections import defaultdict

METRICS = {
    "bulk": [("mb_per_s", "MB/s", "higher"), ("process_ns_per_seg", "process ns/seg", "lower"),
             ("dispatch_ns_per_seg", "dispatch ns/seg", "lower")],
    "rr": [("ns_per_rt", "ns/round trip", "lower")],
    "net": [("gbps", "Gb/s", "higher"), ("cpu_ns_per_byte", "CPU ns/byte", "lower")],
}

def boot_ci(xs, n=2000, seed=1):
    if len(xs) < 2:
        return (xs[0], xs[0]) if xs else (float("nan"), float("nan"))
    rnd = random.Random(seed)
    ms = sorted(st.median(rnd.choice(xs) for _ in xs) for _ in range(n))
    return ms[int(0.025 * n)], ms[int(0.975 * n) - 1]

def main():
    a = argparse.ArgumentParser()
    a.add_argument("csv", nargs="+"); a.add_argument("--md")
    o = a.parse_args()
    by = defaultdict(lambda: defaultdict(dict))  # (exp, config) -> build -> rep -> values
    for path in o.csv:
        for r in csv.DictReader(open(path)):
            vals = dict(zip(r["fields"].split(","), r["values"].split(",")))
            by[(r["exp"], r["config"])][r["build"]][int(r["rep"])] = vals
    out, mismatches = [], []
    for exp in sorted(set(e for e, _ in by)):
        keys = sorted(k for k in by if k[0] == exp)
        kinds = sorted(set("net" if exp != "S1" else k[1].split()[0] for k in keys))
        for kind in kinds:
            ms = METRICS[kind]
            out.append("\n### %s, %s\n" % (exp, kind))
            out.append("| configuration | " + " | ".join("%s orig | fork | fork/orig [95%% CI]" % lab for _, lab, _ in ms) + " | reps |")
            out.append("|---|" + "---:|---:|---|" * len(ms) + "---:|")
            for k in keys:
                if ("net" if exp != "S1" else k[1].split()[0]) != kind:
                    continue
                d = by[k]
                reps = sorted(set(d.get("orig", {})) & set(d.get("fork", {})))
                if exp == "S1":
                    for r in reps:
                        if (d["orig"][r]["segments"], d["orig"][r]["checksum"]) != (d["fork"][r]["segments"], d["fork"][r]["checksum"]):
                            mismatches.append("%s rep %d" % (k[1], r))
                cells = []
                for key, _, better in ms:
                    ov = [float(d["orig"][r][key]) for r in reps]
                    fv = [float(d["fork"][r][key]) for r in reps]
                    ratios = [f / x for f, x in zip(fv, ov) if x > 0]
                    if not ratios:
                        cells.append("- | - | -"); continue
                    lo, hi = boot_ci(ratios)
                    mark = "" if lo <= 1 <= hi else ("**" if (better == "higher") == (lo > 1) else "*")
                    cells.append("%.4g | %.4g | %s%.3f [%.3f, %.3f]%s" % (st.median(ov), st.median(fv), mark, st.median(ratios), lo, hi, mark))
                out.append("| %s | %s | %d |" % (k[1], " | ".join(cells), len(reps)))
    out.append("\nRatios marked ** favour the fork, * the original (interval excludes 1); unmarked: no difference.")
    out.append("S1 runs where the builds did different work: %s" % (", ".join(mismatches) if mismatches else "none"))
    text = "\n".join(out) + "\n"
    print(text)
    if o.md:
        open(o.md, "w").write(text)

if __name__ == "__main__":
    main()
