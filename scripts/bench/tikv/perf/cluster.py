#!/usr/bin/env python3
"""[TiKV perf] The multi-machine runs of docs/ghost-log/tikv/perf.md §2, driven from the client machine.

  cluster.py deploy --pd IP --tikv IP1,IP2,IP3 [--key ~/.ssh/id_ed25519]
      a tiup cluster `tkperf` at v8.5.8: PD and TiDB on --pd, TiKV on the three --tikv hosts (data on /mnt/nvme)
  cluster.py load
      the data sets: go-ycsb's (RECORDS x 1 KB, TiKV's transactional API) and sysbench's (TABLES x ROWS, through TiDB)
  cluster.py switch --bins DIR --build B
      the build's tikv-server swapped in (as `run` does before each build's configurations)
  cluster.py run --bins DIR --out results.csv [--builds b0,b1core] [--reps 3]
      per repetition, the builds in rotated order: the build's tikv-server swapped in (tiup cluster patch, offline:
      TiKV stopped, patched, started, on the same data), a warm-up, then every configuration; one CSV row per run in
      the columns of the other studies (build, rep, exp, config, fields, values, load1, started). With as many
      repetitions as builds (or a multiple) the rotation is a Latin square: every build in every position equally
      often. Each row also carries the TiKV processes' CPU over the run (`tikv_cpu_s`, the three nodes' sum of user +
      system time, read before and after from /proc over ssh).

DIR holds <build>/tikv-server. go-ycsb at ~/go-ycsb, sysbench and the mysql client installed, tiup at ~/.tiup.
"""
import argparse, csv, os, re, subprocess, sys, tarfile, tempfile, time

TIUP = os.path.expanduser("~/.tiup/bin/tiup")
YCSB = os.path.expanduser("~/go-ycsb/bin/go-ycsb")
WL = os.path.expanduser("~/go-ycsb/workloads")
CLUSTER, VERSION = "tkperf", "v8.5.8"
RECORDS, TABLES, ROWS = 5_000_000, 16, 1_000_000
YCSB_GRID = [(w, t) for w in ("workloada", "workloadb", "workloadc", "workloadf") for t in (16, 64, 256)]
SB_GRID = [(w, t) for w in ("oltp_point_select", "oltp_read_write", "oltp_update_index") for t in (16, 64, 256)]
SECS, SB_WARM = 60, 10


def sh(cmd, check=True, **kw):
    print("+", cmd if isinstance(cmd, str) else " ".join(cmd), flush=True)
    return subprocess.run(cmd, shell=isinstance(cmd, str), check=check, text=True, **kw)


def pd_of(o):
    return open(os.path.expanduser("~/tkperf-pd")).read().strip()


def tikv_hosts():
    """The TiKV hosts of the deployed topology (deploy writes it)."""
    lines = open(os.path.expanduser("~/tkperf-topology.yaml")).read().split("tikv_servers:")[1].splitlines()
    return [l.split("host:")[1].strip() for l in lines if "host:" in l]


def tikv_cpu_s(hosts, key="~/.ssh/id_ed25519"):
    """The TiKV processes' cumulative user + system CPU seconds, summed over the hosts (one ssh per host, in parallel)."""
    cmd = "for p in $(pgrep -x tikv-server); do awk '{print $14+$15}' /proc/$p/stat; done; getconf CLK_TCK"
    procs = [subprocess.Popen(["ssh", "-i", os.path.expanduser(key), "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=no",
                               h, cmd], stdout=subprocess.PIPE, text=True) for h in hosts]
    total = 0.0
    for p in procs:
        out = p.communicate(timeout=30)[0].split()
        if len(out) >= 2:
            total += sum(float(x) for x in out[:-1]) / float(out[-1])
    return total


def deploy(o):
    tikv = o.tikv.split(",")
    topo = ["global:", "  user: ubuntu", "  ssh_port: 22", "  deploy_dir: /home/ubuntu/tidb-deploy",
            "  data_dir: /home/ubuntu/tidb-data", "pd_servers:", "  - host: %s" % o.pd, "tidb_servers:", "  - host: %s" % o.pd,
            "tikv_servers:"]
    for h in tikv:
        topo += ["  - host: %s" % h, "    data_dir: /mnt/nvme/tikv-data"]
    p = os.path.expanduser("~/tkperf-topology.yaml")
    open(p, "w").write("\n".join(topo) + "\n")
    open(os.path.expanduser("~/tkperf-pd"), "w").write(o.pd)
    sh([TIUP, "cluster", "deploy", CLUSTER, VERSION, p, "--user", "ubuntu", "-i", os.path.expanduser(o.key), "--yes"])
    sh([TIUP, "cluster", "start", CLUSTER])


def mysql(pd, q):
    return sh(["mysql", "-h", pd, "-P", "4000", "-u", "root", "-e", q], capture_output=True)


def load(o):
    pd = pd_of(o)
    sh("%s load tikv -P %s/workloada -p tikv.pd=%s:2379 -p tikv.type=txn -p recordcount=%d -p threadcount=128" % (YCSB, WL, pd, RECORDS))
    mysql(pd, "create database if not exists sbtest")
    sh("sysbench oltp_read_write --mysql-host=%s --mysql-port=4000 --mysql-user=root --mysql-db=sbtest --tables=%d "
       "--table-size=%d --threads=16 prepare" % (pd, TABLES, ROWS))


def switch(o, build):
    """The build's tikv-server in place of the cluster's, TiKV stopped meanwhile (data kept)."""
    d = tempfile.mkdtemp()
    tgz = os.path.join(d, "tikv-%s.tar.gz" % build)
    with tarfile.open(tgz, "w:gz") as t:
        t.add(os.path.join(o.bins, build, "tikv-server"), arcname="tikv-server")
    sh([TIUP, "cluster", "stop", CLUSTER, "-R", "tikv", "--yes"])
    sh([TIUP, "cluster", "patch", CLUSTER, tgz, "-R", "tikv", "--offline", "--yes"])
    sh([TIUP, "cluster", "start", CLUSTER, "-R", "tikv"])
    time.sleep(20)


def ycsb(pd, w, threads, secs):
    # go-ycsb ignores `maxexecutiontime` here (a 60 s warm-up ran for 1 h 46 min, 2026-11-03): the run is bounded from
    # outside; on SIGINT it stops and prints its usual final summary ("Run finished")
    r = sh("timeout -s INT %d %s run tikv -P %s/%s -p tikv.pd=%s:2379 -p tikv.type=txn -p recordcount=%d "
           "-p operationcount=1000000000 -p threadcount=%d" % (secs, YCSB, WL, w, pd, RECORDS, threads), check=False,
           capture_output=True, timeout=secs + 120)
    out = r.stdout + r.stderr
    final = out.split("Run finished")[-1] if "Run finished" in out else out
    m = {}
    for line in final.splitlines():
        g = re.match(r"^(\w+)\s+- Takes\(s\): ([\d.]+), Count: (\d+), OPS: ([\d.]+), Avg\(us\): (\d+), Min\(us\): (\d+), "
                     r"Max\(us\): (\d+), 50th\(us\): (\d+), 90th\(us\): (\d+), 95th\(us\): (\d+), 99th\(us\): (\d+)", line.strip())
        if g:
            op = g.group(1).lower()
            m.update({op + "_ops": g.group(4), op + "_count": g.group(3), op + "_avg_us": g.group(5), op + "_p50_us": g.group(8),
                      op + "_p99_us": g.group(11)})
    # operations that failed; about one per thread is the operation in flight when SIGINT ends the run
    m["errors_incl_stop"] = str(sum(int(x) for x in re.findall(r"_ERROR\s+- Takes\(s\): [\d.]+, Count: (\d+)", final)))
    return m


def sysbench(pd, w, threads, secs, hosts):
    # sysbench 1.0.20 (Ubuntu 24.04's) has no --warmup-time: a separate SB_WARM-second run first, its result dropped
    base = ("sysbench %s --mysql-host=%s --mysql-port=4000 --mysql-user=root --mysql-db=sbtest --tables=%d --table-size=%d "
            "--threads=%d --report-interval=0 --percentile=99 --mysql-ignore-errors=all" % (w, pd, TABLES, ROWS, threads))
    sh(base + " --time=%d run" % SB_WARM, check=False, capture_output=True)
    c0 = tikv_cpu_s(hosts)   # the measured run's CPU only (not the warm-up's)
    r = sh(base + " --time=%d run" % secs, check=False, capture_output=True)
    cpu = tikv_cpu_s(hosts) - c0
    out = r.stdout
    get = lambda rx: (re.search(rx, out) or [None, "0"])[1]
    return {"tps": get(r"transactions:\s+\d+\s+\(([\d.]+) per sec"), "qps": get(r"queries:\s+\d+\s+\(([\d.]+) per sec"),
            "lat_avg_ms": get(r"avg:\s+([\d.]+)"), "lat_p99_ms": get(r"99th percentile:\s+([\d.]+)"),
            "errors": get(r"ignored errors:\s+(\d+)"), "exit": str(r.returncode), "tikv_cpu_s": "%.2f" % cpu}


def run(o):
    pd = pd_of(o)
    builds = o.builds.split(",")
    hosts = tikv_hosts()
    new = not os.path.exists(o.out)
    with open(o.out, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(["build", "rep", "exp", "config", "fields", "values", "load1", "started"])
        for rep in range(o.reps):
            for build in builds[rep % len(builds):] + builds[:rep % len(builds)]:
                switch(o, build)
                ycsb(pd, "workloadc", 64, 60)   # warm-up: the block cache starts cold after the restart
                for wl, t in YCSB_GRID:
                    started = time.strftime("%Y-%m-%dT%H:%M:%S")
                    c0 = tikv_cpu_s(hosts)
                    m = ycsb(pd, wl, t, SECS)
                    m["tikv_cpu_s"] = "%.2f" % (tikv_cpu_s(hosts) - c0)
                    w.writerow([build, rep, "YCSB", "%s threads=%d" % (wl, t), ",".join(m), ",".join(m.values()),
                                open("/proc/loadavg").read().split()[0], started]); fh.flush()
                    print("%s rep %d %s t=%d: %s ops/s, p99 %s us, errors %s" % (build, rep, wl, t, m.get("total_ops"),
                          m.get("total_p99_us"), m.get("errors_incl_stop")), flush=True)
                for wl, t in SB_GRID:
                    started = time.strftime("%Y-%m-%dT%H:%M:%S")
                    m = sysbench(pd, wl, t, SECS, hosts)
                    w.writerow([build, rep, "SB", "%s threads=%d" % (wl, t), ",".join(m), ",".join(m.values()),
                                open("/proc/loadavg").read().split()[0], started]); fh.flush()
                    print("%s rep %d %s t=%d: %s tps, p99 %s ms, errors %s" % (build, rep, wl, t, m["tps"], m["lat_p99_ms"],
                          m["errors"]), flush=True)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("cmd", choices=["deploy", "load", "run", "switch"])
    a.add_argument("--build")
    a.add_argument("--pd"); a.add_argument("--tikv"); a.add_argument("--key", default="~/.ssh/id_ed25519")
    a.add_argument("--bins"); a.add_argument("--out"); a.add_argument("--builds", default="b0,b1core")
    a.add_argument("--reps", type=int, default=3)
    o = a.parse_args()
    {"deploy": deploy, "load": load, "run": run, "switch": lambda o: switch(o, o.build)}[o.cmd](o)


if __name__ == "__main__":
    main()
