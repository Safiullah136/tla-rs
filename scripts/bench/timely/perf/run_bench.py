#!/usr/bin/env python3
"""[perf] Timely: the original and the fork (scripts/bench/timely/fork/make_fork.sh: timely with the verified
progress core), back to back per configuration and repetition, the order alternating from one repetition to the
next (docs/ghost-log/timely/perf.md). Every run is pinned with taskset. Recorded per run: wall time, CPU time
(user + sys) and peak RSS of the child (wait4), the load average before the run, and the example's own measure:

  group 1 (data-bound)   exchange, pagerank, bfs, hashjoin, unionfind: wall time for a fixed amount of work
  group 2 (progress)     barrier: wall time for N rounds of a loop that only tracks progress;
                         event_driven D L: rounds per second over a window (from its "round R complete" lines,
                         every 1,000 rounds, after a warm-up), and the time to build the D dataflows
  group 3 (latency)      openloop RATE DUR: the latency distribution worker 0 prints (p50, p99, p99.9), at
                         offered rates from 1e6 to 1e9 records per second; a run that does not finish in
                         3 x DUR + 10 s is recorded as overloaded

Usage: run_bench.py --orig DIR --fork DIR --out CSV [--groups 1,2,3] [--reps 10] [--reps-slow 5]
                    [--cpus 0-15] [--quick] [--perf] [--examples event_driven,openloop] [--workers 1,16]
DIR is a directory holding the example binaries. --perf adds `perf stat` (instructions, cycles, user space).
--examples and --workers keep only the named examples and worker counts of the selected groups (to complete an
interrupted run, or for a follow-up).
"""
import argparse, csv, os, re, signal, subprocess, sys, tempfile, threading, time

# D5's arguments, bfs x10 and hashjoin x4: at 16 workers they ran for about 50 ms on a c7i.8xlarge, start-up territory
DATA = [('exchange', '1000000 200'), ('pagerank', '50000 500000'), ('bfs', '10000000 100000000'),
        ('hashjoin', '100000 4000000 10000'), ('unionfind', '1000000 10000000 100000')]
WORKERS = [1, 2, 4, 8, 16]
ED = [(d, l, rec) for d in (1, 100, 1000) for l in (1, 10, 100) for rec in ('',)] + [(100, 10, 'record')]
ED_WORKERS = [1, 4]
OL_RATES = [10**6, 4 * 10**6, 16 * 10**6, 64 * 10**6, 128 * 10**6, 256 * 10**6, 512 * 10**6, 10**9]
OL_WORKERS = [1, 4, 16]
ED_WINDOW, ED_WARMUP, OL_DUR = 8.0, 2.0, 5


def configs(groups, quick):
    out = []
    ws = [1, 4] if quick else WORKERS
    if 1 in groups:
        for ex, args in (DATA[:2] if quick else DATA):
            for w in ws: out.append(dict(group=1, example=ex, args=args, workers=w, kind='wall'))
    if 2 in groups:
        for w in ws: out.append(dict(group=2, example='barrier', args='1000000', workers=w, kind='wall'))
        for d, l, rec in (ED[:2] if quick else ED):
            for w in ED_WORKERS:
                out.append(dict(group=2, example='event_driven', args=f'{d} {l} {rec}'.strip(), workers=w, kind='ed'))
    if 3 in groups:
        for w in ([1, 16] if quick else OL_WORKERS):
            for r in (OL_RATES[:3] if quick else OL_RATES):
                out.append(dict(group=3, example='openloop', args=f'{r} {OL_DUR}', workers=w, kind='ol'))
    return out


DUR = re.compile(r'^([0-9.]+)(ns|µs|us|ms|s)$')
def dur_s(t):
    m = DUR.match(t)
    if not m: return None
    return float(m.group(1)) * {'ns': 1e-9, 'µs': 1e-6, 'us': 1e-6, 'ms': 1e-3, 's': 1.0}[m.group(2)]


def parse_ed(text):
    """event_driven: the build time (the latest worker's) and rounds per second after the warm-up."""
    built, rounds = [], {}
    for line in text.splitlines():
        parts = line.split('\t')
        if len(parts) != 2: continue
        t = dur_s(parts[0])
        if t is None: continue
        if 'dataflows built' in parts[1]: built.append(t)
        m = re.match(r'round (\d+) complete', parts[1])
        if m: r = int(m.group(1)); rounds[r] = max(rounds.get(r, 0.0), t)
    pts = sorted((t, r) for r, t in rounds.items() if t >= ED_WARMUP)
    rate = (pts[-1][1] - pts[0][1]) / (pts[-1][0] - pts[0][0]) if len(pts) >= 2 and pts[-1][0] > pts[0][0] else float('nan')
    return dict(build_s=max(built) if built else float('nan'), rounds_per_s=rate)


def parse_ol(text):
    """openloop: worker 0 prints `latency_ns<TAB>fraction of samples at or above it` (a CCDF), ascending."""
    rows = []
    for line in text.splitlines():
        p = line.split('\t')
        if len(p) == 2:
            try: rows.append((float(p[0]), float(p[1])))
            except ValueError: pass
    def q(p):
        for lat, frac in rows:
            if frac <= 1 - p: return lat
        return rows[-1][0] if rows else float('nan')
    return dict(p50_ns=q(.5), p99_ns=q(.99), p999_ns=q(.999), max_ns=rows[-1][0] if rows else float('nan'))


def run(binary, args, workers, cpus, kind, perf):
    cmd = ['taskset', '-c', cpus]
    pfile = None
    if perf:
        pfile = tempfile.NamedTemporaryFile(prefix='perf', suffix='.csv', delete=False).name
        cmd += ['perf', 'stat', '-x,', '-e', 'instructions:u,cycles:u', '-o', pfile]
    cmd += [binary] + args.split() + ['-w', str(workers)]
    out = tempfile.TemporaryFile()
    load = os.getloadavg()[0]
    t0 = time.perf_counter()
    # SIGINT back to its default in the child: under `nohup ... &` it is inherited ignored, and event_driven,
    # stopped by SIGINT, would run on past its window (2026-11-02, 1 h 43 min until killed)
    p = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT, start_new_session=True,
                         preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
    limit = ED_WINDOW if kind == 'ed' else (3 * OL_DUR + 10 if kind == 'ol' else 600)
    # the window or the time limit: event_driven runs until stopped (SIGINT, so `perf stat` still reports);
    # an openloop or fixed-work run that exceeds its limit is killed
    fired = []
    def stop():
        fired.append(1)
        try: os.killpg(p.pid, signal.SIGINT if kind == 'ed' else signal.SIGKILL)
        except ProcessLookupError: pass
    timer = threading.Timer(limit, stop); timer.start()
    pid, st, ru = os.wait4(p.pid, 0)   # blocking: the wall time is the child's, to the clock's resolution
    wall = time.perf_counter() - t0
    timer.cancel()
    status = ('window' if kind == 'ed' else 'timeout') if fired else 'ok'
    if status == 'ok' and os.waitstatus_to_exitcode(st) != 0: status = 'exit%d' % os.waitstatus_to_exitcode(st)
    out.seek(0); text = out.read().decode('utf-8', 'replace'); out.close()
    row = dict(wall_s=wall, cpu_s=ru.ru_utime + ru.ru_stime, maxrss_kb=ru.ru_maxrss, load1=load, status=status)
    if kind == 'ed': row.update(parse_ed(text))
    if kind == 'ol':
        row.update(parse_ol(text))
        if status == 'timeout': row['status'] = 'overloaded'
    if pfile:
        for line in open(pfile):
            f = line.strip().split(',')
            if len(f) > 2 and f[2].startswith('instructions'): row['instructions'] = f[0]
            if len(f) > 2 and f[2].startswith('cycles'): row['cycles'] = f[0]
        os.unlink(pfile)
    return row


FIELDS = ['group', 'example', 'args', 'workers', 'build', 'rep', 'status', 'wall_s', 'cpu_s', 'maxrss_kb', 'load1',
          'build_s', 'rounds_per_s', 'p50_ns', 'p99_ns', 'p999_ns', 'max_ns', 'instructions', 'cycles']


def main():
    a = argparse.ArgumentParser()
    a.add_argument('--orig', required=True); a.add_argument('--fork', required=True); a.add_argument('--out', required=True)
    a.add_argument('--groups', default='1,2,3'); a.add_argument('--reps', type=int, default=10)
    a.add_argument('--reps-slow', type=int, default=5); a.add_argument('--cpus', default='0-15')
    a.add_argument('--quick', action='store_true'); a.add_argument('--perf', action='store_true')
    a.add_argument('--examples', default=''); a.add_argument('--workers', default='')
    o = a.parse_args()
    groups = {int(g) for g in o.groups.split(',')}
    cfgs = configs(groups, o.quick)
    if o.examples: cfgs = [c for c in cfgs if c['example'] in o.examples.split(',')]
    if o.workers: cfgs = [c for c in cfgs if str(c['workers']) in o.workers.split(',')]
    new = not os.path.exists(o.out)
    f = open(o.out, 'a', newline=''); w = csv.DictWriter(f, FIELDS, extrasaction='ignore')
    if new: w.writeheader()
    for c in cfgs:
        reps = o.reps_slow if c['kind'] in ('ed', 'ol') else o.reps
        if o.quick: reps = 2
        for rep in range(reps):
            order = [('orig', o.orig), ('fork', o.fork)]
            if rep % 2: order.reverse()
            for build, d in order:
                r = run(os.path.join(d, c['example']), c['args'], c['workers'], o.cpus, c['kind'], o.perf)
                r.update(group=c['group'], example=c['example'], args=c['args'], workers=c['workers'], build=build, rep=rep)
                w.writerow(r); f.flush()
                print('%s %-12s %-22s w=%-2d %s rep=%d %s wall=%.3f %s' % (time.strftime('%H:%M:%S'), c['example'], c['args'],
                      c['workers'], build, rep, r['status'], r['wall_s'],
                      ('rps=%.0f' % r['rounds_per_s']) if 'rounds_per_s' in r else (('p99=%.0fus' % (r['p99_ns'] / 1e3)) if 'p99_ns' in r else '')),
                      flush=True)
    f.close()


if __name__ == '__main__':
    main()
