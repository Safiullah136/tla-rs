#!/usr/bin/env python3
"""[perf] The grids of S1, S2 and S3 (docs/ghost-log/smoltcp/perf.md): the original and the fork, every
configuration, REPS times. The two builds of one configuration run back to back, in alternating order from one
repetition to the next, so that drift in the machine hits both alike. Each run is pinned (`taskset`), and the
machine's load average is recorded with it.

  run_grid.py --exp S1|S2|S3 --bins DIR --out results.csv [--reps 10] [--cpus 2] [--only SUBSTR]
              [--duration 8] [--warmup 2] [--tap tap0]

DIR holds orig/{nbench,loopback_benchmark,benchmark} and fork/{...} (build.sh's pkg). S3 needs the TAP device of
upstream's README (smoltcp at 192.168.69.1, Linux at 192.168.69.100 on `--tap`) and sudo for `ip` and `tc`:
before each configuration the TAP's MTU and its netem qdisc are set. Appends one row per run: build, rep, exp,
the configuration, the program's CSV fields, load average, start time.
"""
import argparse, csv, os, subprocess, time

GiB = 1 << 30

def s1_grid():
    g = []
    for mtu in (576, 1500, 9000):
        for buf in (4096, 65536, 1 << 20):
            for write in (64, 1460, 65536):
                g.append(("bulk mtu=%d buf=%d write=%d" % (mtu, buf, write),
                          dict(MODE="bulk", MTU=mtu, BUF=buf, WRITE=write, BYTES=GiB // 4 if write == 64 else GiB)))
    for msg, count in ((64, 2_000_000), (1024, 1_000_000), (16384, 200_000)):
        g.append(("rr msg=%d" % msg, dict(MODE="rr", MTU=1500, BUF=65536, MSG=msg, COUNT=count)))
    return g

def s2_grid():
    return [("loopback buf=%d cc=%s" % (buf, cc), dict(BUF=buf, CC=cc))
            for buf in (4096, 65536, 1 << 20) for cc in ("none", "reno", "cubic")]

def s3_grid():
    g = []
    for mode in ("reader", "writer"):
        for mtu in (1500, 9000):
            for buf in (16384, 65535, 1 << 20):
                g.append(("%s mtu=%d buf=%d path=none" % (mode, mtu, buf), dict(MODE=mode, MTU=mtu, BUF=buf, NETEM="")))
        for path, netem in (("delay1ms", "delay 1ms"), ("loss0.1", "loss 0.1%"), ("loss1", "loss 1%")):
            g.append(("%s mtu=1500 buf=%d path=%s" % (mode, 1 << 20, path),
                      dict(MODE=mode, MTU=1500, BUF=1 << 20, NETEM=netem)))
    return g

def sh(cmd):
    subprocess.run(cmd, shell=True, check=True)

def main():
    a = argparse.ArgumentParser()
    a.add_argument("--exp", required=True, choices=["S1", "S2", "S3"])
    a.add_argument("--bins", required=True); a.add_argument("--out", required=True)
    a.add_argument("--reps", type=int, default=10); a.add_argument("--cpus", default="2")
    a.add_argument("--only", default=""); a.add_argument("--duration", type=int, default=8)
    a.add_argument("--warmup", type=int, default=2); a.add_argument("--tap", default="tap0")
    a.add_argument("--timeout", type=int, default=300)
    o = a.parse_args()
    grid = {"S1": s1_grid, "S2": s2_grid, "S3": s3_grid}[o.exp]()
    grid = [(k, v) for (k, v) in grid if o.only in k]
    prog = {"S1": "nbench", "S2": "loopback_benchmark", "S3": "benchmark"}[o.exp]
    bins = {b: os.path.join(os.path.abspath(o.bins), b, prog) for b in ("orig", "fork")}
    print("%s: %d configurations x 2 builds x %d reps" % (o.exp, len(grid), o.reps), flush=True)
    new = not os.path.exists(o.out)
    with open(o.out, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(["build", "rep", "exp", "config", "fields", "values", "load1", "started"])
        for rep in range(o.reps):
            order = ["orig", "fork"] if rep % 2 == 0 else ["fork", "orig"]
            for (key, cfg) in grid:
                env = dict(os.environ, **{k: str(v) for k, v in cfg.items()})
                args = []
                if o.exp in ("S2", "S3"):
                    env.update(DURATION=str(o.duration), WARMUP=str(o.warmup))
                if o.exp == "S3":
                    sh("sudo ip link set %s mtu %d" % (o.tap, cfg["MTU"]))
                    sh("sudo tc qdisc del dev %s root 2>/dev/null || true" % o.tap)
                    if cfg["NETEM"]:
                        sh("sudo tc qdisc add dev %s root netem %s" % (o.tap, cfg["NETEM"]))
                    args = ["--tap", o.tap, cfg["MODE"]]
                for name in order:
                    cmd = (["taskset", "-c", o.cpus] if o.cpus else []) + [bins[name]] + args
                    load1 = open("/proc/loadavg").read().split()[0]
                    started = time.strftime("%Y-%m-%dT%H:%M:%S")
                    try:
                        r = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=o.timeout)
                        out = r.stdout.splitlines()
                        line = [l for l in out if l.startswith("CSV,")]
                        fields = [l for l in out if l.startswith("# ")]
                    except subprocess.TimeoutExpired:
                        line, fields = [], []
                    if not line:
                        print("FAILED %s rep %d %s" % (name, rep, key), flush=True)
                        continue
                    f = fields[-1].split()[-1] if fields else ""
                    w.writerow([name, rep, o.exp, key, f, line[-1][4:], load1, started]); fh.flush()
                    print("%s rep %d %s: %s" % (name, rep, key, line[-1][4:]), flush=True)
            if o.exp == "S3":
                sh("sudo tc qdisc del dev %s root 2>/dev/null || true" % o.tap)

if __name__ == "__main__":
    main()
