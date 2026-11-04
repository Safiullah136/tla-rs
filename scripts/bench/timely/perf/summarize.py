#!/usr/bin/env python3
"""[perf] Summary of a run_bench.py CSV (docs/ghost-log/timely/perf.md). Every measure is put as a time, so that one
reading serves all: wall time (groups 1 and 2), time per round (event_driven: 1 / rounds per second), latency
(openloop). Per configuration: the median of each build and the slowdown fork / original, paired by repetition
(the two builds of one configuration and repetition ran back to back), with a bootstrap 95% interval of the median
slowdown. Above 1 the fork is slower; a difference counts only when the interval excludes 1. CPU time and peak RSS
are summarized the same way for groups 1 and 2.

Usage: summarize.py RUNS.csv [--md OUT.md] [--curves OUT.csv]
"""
import argparse, csv, random, statistics as st
from collections import defaultdict


def boot_ci(xs, n=4000, seed=1):
    rnd = random.Random(seed)
    meds = sorted(st.median(rnd.choice(xs) for _ in xs) for _ in range(n))
    return meds[int(0.025 * n)], meds[int(0.975 * n) - 1]


def cell(rows, key, inv=False):
    """median of each build and the paired slowdown for one configuration."""
    by = defaultdict(dict)
    for r in rows:
        v = r.get(key, '')
        if v in ('', 'nan') or r['status'] not in ('ok', 'window'): continue
        v = float(v)
        if v != v or v <= 0: continue
        by[int(r['rep'])][r['build']] = 1.0 / v if inv else v
    pairs = [(d['orig'], d['fork']) for d in by.values() if 'orig' in d and 'fork' in d]
    if not pairs: return None
    o = st.median(p[0] for p in pairs); f = st.median(p[1] for p in pairs)
    ratios = [b / a for a, b in pairs]
    lo, hi = boot_ci(ratios)
    return dict(orig=o, fork=f, ratio=st.median(ratios), lo=lo, hi=hi, n=len(pairs))


def fmt(c, unit=1.0, digits=3):
    if not c: return 'n/a | n/a | n/a'
    flag = '' if c['lo'] <= 1 <= c['hi'] else (' **slower**' if c['lo'] > 1 else ' **faster**')
    return '%.*g | %.*g | %.3f [%.3f, %.3f]%s' % (digits, c['orig'] / unit, digits, c['fork'] / unit, c['ratio'], c['lo'], c['hi'], flag)


def main():
    a = argparse.ArgumentParser(); a.add_argument('csv'); a.add_argument('--md'); a.add_argument('--curves')
    o = a.parse_args()
    rows = list(csv.DictReader(open(o.csv)))
    groups = defaultdict(list)
    for r in rows: groups[(int(r['group']), r['example'], r['args'], int(r['workers']))].append(r)
    out = []
    out.append('## Group 1: data-bound examples (wall time, s)\n')
    out.append('| example | args | workers | original | fork | fork / original [95%] | CPU fork / original | peak RSS fork / original |')
    out.append('|---|---|---:|---:|---:|---|---|---|')
    for k in sorted(k for k in groups if k[0] == 1):
        g = groups[k]
        cpu = cell(g, 'cpu_s'); rss = cell(g, 'maxrss_kb')
        out.append('| %s | %s | %d | %s | %s | %s |' % (k[1], k[2], k[3], fmt(cell(g, 'wall_s')),
                   ('%.3f [%.3f, %.3f]' % (cpu['ratio'], cpu['lo'], cpu['hi'])) if cpu else 'n/a',
                   ('%.3f' % rss['ratio']) if rss else 'n/a'))
    out.append('\n## Group 2: progress tracking\n')
    out.append('`barrier 1000000` (wall time, s):\n')
    out.append('| workers | original | fork | fork / original [95%] | CPU fork / original |')
    out.append('|---:|---:|---:|---|---|')
    for k in sorted(k for k in groups if k[0] == 2 and k[1] == 'barrier'):
        g = groups[k]; cpu = cell(g, 'cpu_s')
        out.append('| %d | %s | %s |' % (k[3], fmt(cell(g, 'wall_s')), ('%.3f [%.3f, %.3f]' % (cpu['ratio'], cpu['lo'], cpu['hi'])) if cpu else 'n/a'))
    out.append('\n`event_driven D L` (time per round, µs; build time of the D dataflows, ms):\n')
    out.append('| dataflows × length | workers | original µs/round | fork µs/round | fork / original [95%] | build original ms | build fork ms | build fork / original |')
    out.append('|---|---:|---:|---:|---|---:|---:|---|')
    for k in sorted((k for k in groups if k[0] == 2 and k[1] == 'event_driven'), key=lambda k: ([int(x) for x in k[2].split()[:2]], k[2], k[3])):
        g = groups[k]; c = cell(g, 'rounds_per_s', inv=True); b = cell(g, 'build_s')
        out.append('| %s | %d | %s | %s |' % (k[2].replace(' ', ' × ', 1), k[3], fmt(c, unit=1e-6),
                   ('%.3g | %.3g | %.3f [%.3f, %.3f]' % (b['orig'] * 1e3, b['fork'] * 1e3, b['ratio'], b['lo'], b['hi'])) if b else 'n/a | n/a | n/a'))
    out.append('\n## Group 3: latency under offered load (`openloop`, µs)\n')
    out.append('| workers | offered rate (records/s) | p50 original | p50 fork | p50 fork / original [95%] | p99 original | p99 fork | p99 fork / original [95%] | p99.9 fork / original [95%] | overloaded runs (orig / fork) |')
    out.append('|---:|---:|---:|---:|---|---:|---:|---|---|---|')
    curves = []
    for k in sorted((k for k in groups if k[0] == 3), key=lambda k: (k[3], int(k[2].split()[0]))):
        g = groups[k]
        rate = int(k[2].split()[0])
        c50, c99, c999 = cell(g, 'p50_ns'), cell(g, 'p99_ns'), cell(g, 'p999_ns')
        ov = '%d / %d' % (sum(r['status'] == 'overloaded' and r['build'] == 'orig' for r in g), sum(r['status'] == 'overloaded' and r['build'] == 'fork' for r in g))
        out.append('| %d | %s | %s | %s | %s | %s |' % (k[3], ('%gG' % (rate / 1e9)) if rate >= 10**9 else '%gM' % (rate / 1e6), fmt(c50, unit=1e3), fmt(c99, unit=1e3),
                   ('%.3f [%.3f, %.3f]' % (c999['ratio'], c999['lo'], c999['hi'])) if c999 else 'n/a', ov))
        for b in ('orig', 'fork'):
            vals = lambda key: [float(r[key]) for r in g if r['build'] == b and r['status'] == 'ok' and r.get(key) not in ('', 'nan', None)]
            curves.append(dict(workers=k[3], rate=rate, build=b, p50_us=st.median(vals('p50_ns')) / 1e3 if vals('p50_ns') else '',
                               p99_us=st.median(vals('p99_ns')) / 1e3 if vals('p99_ns') else '', p999_us=st.median(vals('p999_ns')) / 1e3 if vals('p999_ns') else ''))
    text = '\n'.join(out) + '\n'
    print(text)
    if o.md: open(o.md, 'w').write(text)
    if o.curves:
        with open(o.curves, 'w', newline='') as f:
            w = csv.DictWriter(f, ['workers', 'rate', 'build', 'p50_us', 'p99_us', 'p999_us']); w.writeheader(); w.writerows(curves)


if __name__ == '__main__':
    main()
