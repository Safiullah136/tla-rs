#!/usr/bin/env python3
"""[perf] Summary of a run_kad.py result (PREFIX.csv, PREFIX-lat.csv): per configuration, each build's median and its ratio
to the reference build, paired by repetition, with a bootstrap 95% interval of the median ratio. Network configurations
also get the pooled per-operation latencies (p50, p99, max), the stalls (operations over 1 s, summed over the
repetitions), the completed share, the hung operations, the mean requests per operation and the mean routing-table
size when the operations start. With --plot, a latency CDF per network
configuration (every build on one figure).

  summarize_kad.py PREFIX [--ref upstream] [--md OUT.md] [--plot DIR]
"""
import argparse, csv, os, random, statistics as st
from collections import defaultdict

MICRO = ["mode", "workload", "n", "q", "disjoint", "ms", "cpu_ms"]
NET = ["mode", "nodes", "topo", "op", "ops", "concurrency", "disjoint", "alpha", "total_ms", "ok", "stalls", "p50", "p90",
       "p99", "max", "mean_requests", "cpu_ms", "hung"]

def boot_ci(xs, n=2000, seed=1):
    if len(xs) < 2:
        return (xs[0], xs[0]) if xs else (float("nan"), float("nan"))
    rnd = random.Random(seed)
    ms = sorted(st.median(rnd.choice(xs) for _ in xs) for _ in range(n))
    return ms[int(0.025 * n)], ms[int(0.975 * n) - 1]

def pct(v, q):
    v = sorted(v)
    return v[max(0, min(len(v) - 1, int(-(-q * len(v) // 1)) - 1))] if v else float("nan")

def main():
    a = argparse.ArgumentParser()
    a.add_argument("prefix"); a.add_argument("--ref", default="upstream"); a.add_argument("--md"); a.add_argument("--plot")
    o = a.parse_args()
    runs = defaultdict(lambda: defaultdict(dict))  # conf -> build -> rep -> fields
    envs = {}
    for r in csv.DictReader(open(o.prefix + ".csv")):
        f = r["fields"].split(",")
        d = dict(zip(MICRO if f[0] == "micro" else NET, f))
        d["table"] = (r.get("table") or "").split(",")[0]
        runs[int(r["conf"])][r["build"]][int(r["rep"])] = d
        envs[int(r["conf"])] = r["env"]
    lats = defaultdict(lambda: defaultdict(list))  # conf -> build -> [ms]
    if os.path.exists(o.prefix + "-lat.csv"):
        for r in csv.DictReader(open(o.prefix + "-lat.csv")):
            ms = float(r["ms"])
            if ms >= 0:
                lats[int(r["conf"])][r["build"]].append(ms)
    out = []
    for ci in sorted(runs):
        builds = runs[ci]
        mode = next(iter(next(iter(builds.values())).values()))["mode"]
        key = "ms" if mode == "micro" else "total_ms"
        out.append("\n### conf %d: %s\n" % (ci, envs[ci]))
        if mode == "micro":
            out.append("| build | median ms | ratio to %s [95%%] | CPU ms | reps |" % o.ref)
            out.append("|---|---:|---|---:|---:|")
        else:
            out.append("| build | median total ms | ratio to %s [95%%] | done | hung | stalls >1 s | stall rate | mean ms | p50 ms | p99 ms | max ms | requests/op | table | CPU ms | reps |" % o.ref)
            out.append("|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        ref = builds.get(o.ref, {})
        for b in sorted(builds, key=lambda x: (x != o.ref, x)):
            reps = builds[b]
            vals = [float(reps[r][key]) for r in sorted(reps)]
            common = sorted(set(reps) & set(ref))
            ratios = [float(reps[r][key]) / float(ref[r][key]) for r in common if float(ref[r][key]) > 0]
            if b == o.ref or not ratios:
                rs = "-"
            else:
                lo, hi = boot_ci(ratios)
                rs = "%.3f [%.3f, %.3f]" % (st.median(ratios), lo, hi)
            cpu = st.median(float(reps[r]["cpu_ms"]) for r in reps)
            if mode == "micro":
                out.append("| %s | %.2f | %s | %.0f | %d |" % (b, st.median(vals), rs, cpu, len(reps)))
            else:
                ops = sum(int(reps[r]["ops"]) for r in reps)
                ok = sum(int(reps[r]["ok"]) for r in reps)
                stalls = sum(int(reps[r]["stalls"]) for r in reps)
                hung = sum(int(reps[r].get("hung") or 0) for r in reps)
                L = lats[ci][b]
                req = st.mean(float(reps[r]["mean_requests"]) for r in reps)
                tabs = [float(reps[r]["table"]) for r in reps if reps[r]["table"]]
                tab = "%.1f" % st.mean(tabs) if tabs else "-"
                out.append("| %s | %.0f | %s | %d/%d | %d | %d | %.2f%% | %.1f | %.1f | %.1f | %.0f | %.1f | %s | %.0f | %d |" % (
                    b, st.median(vals), rs, ok, ops, hung, stalls, 100.0 * stalls / max(ops, 1), st.mean(L) if L else float("nan"),
                    pct(L, 0.5), pct(L, 0.99), max(L) if L else float("nan"), req, tab, cpu, len(reps)))
    text = "\n".join(out) + "\n"
    print(text)
    if o.md:
        open(o.md, "w").write(text)
    if o.plot:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        os.makedirs(o.plot, exist_ok=True)
        for ci in sorted(lats):
            fig, ax = plt.subplots(figsize=(5, 3.5))
            for b, style in zip(sorted(lats[ci], key=lambda x: (x != o.ref, x)), ("-", "--", ":", "-.")):
                v = sorted(lats[ci][b])
                ax.plot(v, [(i + 1) / len(v) for i in range(len(v))], style, label=b)
            ax.set_xscale("log"); ax.set_xlabel("operation latency (ms)"); ax.set_ylabel("CDF")
            ax.set_title(envs[ci].replace("MODE=net ", ""), fontsize=7); ax.legend(fontsize=7); fig.tight_layout()
            for ext in ("png", "pdf"):
                fig.savefig(os.path.join(o.plot, "cdf_conf%d.%s" % (ci, ext)))
            plt.close(fig)

if __name__ == "__main__":
    main()
