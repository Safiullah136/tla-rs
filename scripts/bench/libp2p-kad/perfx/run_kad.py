#!/usr/bin/env python3
"""[perf] The kad grid (docs/ghost-log/libp2p/perf.md): every configuration of a PLAN, every build, REPS times. The builds
of one configuration run back to back, their order rotated from one repetition to the next. Each run is pinned to CPUS
(`taskset`) when given; the load average is recorded with it.

  run_kad.py --plan k1|kad10|kad10-cold|k2|k2-300 --bins name=PATH[,name=PATH...] --out PREFIX [--reps 10] [--cpus 0-31]

Writes PREFIX.csv (one row per run: build, rep, the harness's CSV fields, load, start time, the routing tables'
mean,min,max size when the operations start) and, for network plans,
PREFIX-lat.csv (one row per operation: build, rep, configuration, index, latency, outcome, requests, found).
"""
import argparse, csv, itertools, os, subprocess, time

def grid(**axes):
    keys = list(axes)
    return [dict(zip(keys, vals)) for vals in itertools.product(*(axes[k] for k in keys))]

PLANS = {
    # K1: the verified code alone, no network
    "k1": [dict(MODE="micro", WORKLOAD="add_addresses", N=n) for n in (5000, 20000, 100000)]
        + [dict(MODE="micro", WORKLOAD="queries", N=n, Q=q, DISJOINT=d) for n in (100, 1000) for q in (500, 2000) for d in (0, 1)]
        + [dict(MODE="micro", WORKLOAD="store", N=n) for n in (10000, 100000)],
    # KAD-10: sequential lookups with and without disjoint paths, ring (O-K1's) and random topologies
    # (600 lookups a run: in this harness, where every node runs in a task of its own, a stall hits a few lookups in a
    # thousand, each for the 10 s request timeout; O-K1's single-task harness, 60 lookups, hit it more often)
    # (WARMUP_MS: the operations start after every node's automatic bootstrap; kad10-cold, without it, has that burst of
    # queries about 0.5 s into every run)
    "kad10": [dict(MODE="net", TOPO="ring", NODES=n, OPS=600, CONCURRENCY=c, DISJOINT=d, ALPHA=3, WARMUP_MS=3000) for n in (30, 100) for c in (1, 8) for d in (0, 1)]
        + [dict(MODE="net", TOPO="random", DEGREE=5, NODES=100, OPS=600, CONCURRENCY=c, DISJOINT=d, ALPHA=3, WARMUP_MS=3000) for c in (1, 8) for d in (0, 1)],
    "kad10-cold": [dict(MODE="net", TOPO="ring", NODES=n, OPS=600, CONCURRENCY=c, DISJOINT=d, ALPHA=3) for n in (30, 100) for c in (1, 8) for d in (0, 1)]
        + [dict(MODE="net", TOPO="random", DEGREE=5, NODES=100, OPS=600, CONCURRENCY=c, DISJOINT=d, ALPHA=3) for c in (1, 8) for d in (0, 1)],
    # K2: network size, concurrency, operation, disjoint paths
    "k2": grid(MODE=["net"], TOPO=["random"], DEGREE=[5], NODES=[30, 100, 300], OPS=[300], CONCURRENCY=[1, 8, 64],
               OP=["lookup", "putget"], DISJOINT=[0, 1], ALPHA=[3], WARMUP_MS=[3000]),
    # K2's 300-node part again: at 300 nodes the bootstrap is still running after 3 s, and its queries overlap the
    # measured window (perf.md §6.2)
    "k2-300": grid(MODE=["net"], TOPO=["random"], DEGREE=[5], NODES=[300], OPS=[300], CONCURRENCY=[1, 8, 64],
                   OP=["lookup", "putget"], DISJOINT=[0, 1], ALPHA=[3], WARMUP_MS=[10000]),
}

def main():
    a = argparse.ArgumentParser()
    a.add_argument("--plan", required=True); a.add_argument("--bins", required=True); a.add_argument("--out", required=True)
    a.add_argument("--reps", type=int, default=10); a.add_argument("--cpus", default=""); a.add_argument("--timeout", type=int, default=900)
    o = a.parse_args()
    builds = [tuple(x.split("=", 1)) for x in o.bins.split(",")]
    confs = PLANS[o.plan]
    print("plan %s: %d configurations x %d builds x %d reps" % (o.plan, len(confs), len(builds), o.reps), flush=True)
    new = not os.path.exists(o.out + ".csv")
    with open(o.out + ".csv", "a", newline="") as fh, open(o.out + "-lat.csv", "a", newline="") as fl:
        w = csv.writer(fh); wl = csv.writer(fl)
        if new:
            w.writerow(["build", "rep", "conf", "env", "fields", "load1", "started", "table"])
            wl.writerow(["build", "rep", "conf", "index", "ms", "ok", "requests", "found"])
        for rep in range(o.reps):
            order = builds[rep % len(builds):] + builds[:rep % len(builds)]
            for ci, conf in enumerate(confs):
                env_s = " ".join("%s=%s" % kv for kv in conf.items())
                for name, path in order:
                    env = dict(os.environ, **{k: str(v) for k, v in conf.items()})
                    cmd = (["taskset", "-c", o.cpus] if o.cpus else []) + [os.path.abspath(path)]
                    load1 = open("/proc/loadavg").read().split()[0]
                    started = time.strftime("%Y-%m-%dT%H:%M:%S")
                    try:
                        r = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=o.timeout)
                        out = r.stdout.splitlines()
                    except subprocess.TimeoutExpired:
                        out = []
                    line = [l for l in out if l.startswith("CSV,")]
                    if not line:
                        print("FAILED %s rep %d conf %d (%s)" % (name, rep, ci, env_s), flush=True)
                        continue
                    table = [l[6:] for l in out if l.startswith("TABLE,")]  # routing tables at the start: mean,min,max
                    w.writerow([name, rep, ci, env_s, line[-1][4:], load1, started, table[-1] if table else ""]); fh.flush()
                    for l in out:
                        if l.startswith("LAT,"):
                            wl.writerow([name, rep, ci] + l[4:].split(","))
                    fl.flush()
                    print("%s rep %d conf %d: %s" % (name, rep, ci, line[-1][4:]), flush=True)

if __name__ == "__main__":
    main()
