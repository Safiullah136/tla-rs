#!/usr/bin/env python3
"""[perf] The figure of docs/ghost-log/smoltcp/perf.md §5: every configuration of S1-S3 as the fork's performance
relative to the original, the median of the ratios paired by repetition with summarize.py's bootstrap 95% interval.
Oriented so that above 1 the fork is faster: fork / original for throughput, original / fork for a time (ns per
segment, per round trip, CPU ns per byte). Filled: the interval excludes 1; hollow: no difference. Orange: 4 KiB
socket buffers. Top row S1 (the socket alone), bottom row S2 and S3 (the whole stack), throughput only: their CPU
per byte mirrors it, the smoltcp thread being busy for most of the window (perf.md §5.2).

  plot.py s1.csv s2.csv s3.csv --out perf-data/perf-ratios   (writes .pdf and .png)
"""
import argparse, csv, os, sys, statistics as st
from collections import defaultdict
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize import boot_ci

BLUE, ORANGE = "#2a78d6", "#eb6834"  # categorical slots 1 and 2 (validated, light)
INK, INK2, GRID = "#0b0b0b", "#52514e", "#dcdbd6"
CC_ORDER = {"none": 0, "reno": 1, "cubic": 2}
PATH_ORDER = {"none": 0, "delay1ms": 1, "loss0.1": 2, "loss1": 3}

def load(paths):
    by = defaultdict(lambda: defaultdict(dict))  # (exp, config) -> build -> rep -> values
    for p in paths:
        for r in csv.DictReader(open(p)):
            by[(r["exp"], r["config"])][r["build"]][int(r["rep"])] = dict(zip(r["fields"].split(","), r["values"].split(",")))
    return by

def params(config):
    words = config.split()
    return words[0], dict(w.split("=") for w in words[1:])

def ratio(d, key, better):
    reps = sorted(set(d["orig"]) & set(d["fork"]))
    rs = [(float(d["fork"][r][key]) / float(d["orig"][r][key])) if better == "higher"
          else (float(d["orig"][r][key]) / float(d["fork"][r][key])) for r in reps]
    lo, hi = boot_ci(rs)
    return st.median(rs), lo, hi

def groups(by):
    """Panels -> groups (title, [(cluster label, [(ratio, lo, hi, small_buffer)])])."""
    def series(exp, kind, key, better, order, cluster):
        ks = sorted((k for k in by if k[0] == exp and params(k[1])[0] in kind), key=lambda k: order(params(k[1])))
        out = []
        for k in ks:
            p = params(k[1])
            m, lo, hi = ratio(by[k], key, better)
            c = cluster(p)
            if not out or out[-1][0] != c:
                out.append((c, []))
            out[-1][1].append((m, lo, hi, p[1].get("buf") == "4096"))
        return out
    bulk = lambda p: (int(p[1]["buf"]), int(p[1]["mtu"]), int(p[1]["write"]))
    kib = lambda p: {"4096": "4K", "65536": "64K", "1048576": "1M"}[p[1]["buf"]]
    s2 = lambda p: (int(p[1]["buf"]), CC_ORDER[p[1]["cc"]])
    s3 = lambda p: (PATH_ORDER[p[1]["path"]], int(p[1]["mtu"]), int(p[1]["buf"]))
    s3c = lambda p: "netem" if p[1]["path"] != "none" else "MTU " + p[1]["mtu"]
    return [
        ("S1: the TCP socket alone (no interface, no device)", [
            ("throughput", series("S1", ("bulk",), "mb_per_s", "higher", bulk, kib)),
            ("round trip", series("S1", ("rr",), "ns_per_rt", "lower", lambda p: int(p[1]["msg"]), lambda p: "rr")),
            ("process / segment", series("S1", ("bulk",), "process_ns_per_seg", "lower", bulk, kib)),
            ("dispatch / segment", series("S1", ("bulk",), "dispatch_ns_per_seg", "lower", bulk, kib)),
        ]),
        ("The whole stack, throughput. S2: loopback_benchmark; S3: benchmark against Linux over TAP", [
            ("S2 (CC none, Reno, Cubic)", series("S2", ("loopback",), "gbps", "higher", s2, kib)),
            ("S3 reader (smoltcp sends)", series("S3", ("reader",), "gbps", "higher", s3, s3c)),
            ("S3 writer (smoltcp receives)", series("S3", ("writer",), "gbps", "higher", s3, s3c)),
        ]),
    ]

def draw(ax, panel_title, grps, ylim, notes={}):
    x, ticks, labels, spans = 0.0, [], [], []
    for gi, (title, clusters) in enumerate(grps):
        start = x
        for ci, (clabel, pts) in enumerate(clusters):
            cstart = x
            for m, lo, hi, small in pts:
                col = ORANGE if small else BLUE
                sig = not (lo <= 1 <= hi)
                ax.plot([x, x], [lo, hi], color=col, lw=0.9, solid_capstyle="butt", zorder=2)
                ax.plot([x], [m], marker="o", ms=4.2, mew=1.0, mec=col, mfc=col if sig else "white", zorder=3)
                x += 1
            ticks.append((cstart + x - 1) / 2); labels.append(clabel if len(clusters) > 1 else "")
            if ci == 1 and title in notes:  # the one direct label, beside the group's first cluster (4 KiB)
                ax.text(cstart - 0.6, ylim[0] + 0.006, notes[title], fontsize=6.5, color=INK2, ha="left", va="bottom")
            x += 0.8
        spans.append((start - 0.5, x - 1.3, title))
        x += 2.2
    ax.axhline(1.0, color=INK2, lw=0.8, zorder=1)
    ax.grid(False)
    ax.yaxis.grid(True, color=GRID, lw=0.6, zorder=0)
    ax.set_axisbelow(True)
    for a, b, title in spans:
        ax.text((a + b) / 2, ylim[1], title, ha="center", va="bottom", fontsize=7.5, color=INK)
    for (a, b, _), (c, _, _) in zip(spans, spans[1:]):
        ax.axvline((b + c) / 2, color=GRID, lw=0.6, zorder=0)
    ax.set_xlim(-1.2, x - 2.2 + 0.2)
    ax.set_ylim(*ylim)
    ax.set_xticks(ticks, labels, fontsize=6.5, color=INK2)
    ax.tick_params(axis="x", length=0, pad=2)
    ax.tick_params(axis="y", labelsize=7, colors=INK2, length=2)
    for s in ("top", "right", "bottom"):
        ax.spines[s].set_visible(False)
    ax.spines["left"].set_color(INK2); ax.spines["left"].set_linewidth(0.6)
    ax.set_title(panel_title, loc="left", fontsize=8, color=INK, pad=13)

def main():
    a = argparse.ArgumentParser()
    a.add_argument("csv", nargs="+"); a.add_argument("--out", required=True)
    o = a.parse_args()
    panels = groups(load(o.csv))
    ext = [v for _, grps in panels for _, cl in grps for _, pts in cl for p in pts for v in p[1:3]]
    ylim = (min(0.95, min(ext)) - 0.008, max(1.05, max(ext)) + 0.008)
    plt.rcParams.update({"font.family": "DejaVu Sans", "pdf.fonttype": 42})
    fig, axes = plt.subplots(2, 1, figsize=(7.0, 4.4))
    notes = {"process / segment": "\u2190 4 KiB buffers: process\n    up to 4% slower per call"}
    for ax, (title, grps) in zip(axes, panels):
        draw(ax, title, grps, ylim, notes)
        ax.set_ylabel("fork vs. original\n(> 1: fork faster)", fontsize=7, color=INK2)
    dot = lambda **k: Line2D([], [], ls="none", marker="o", ms=4.2, mew=1.0, **k)
    fig.legend(handles=[dot(mec=ORANGE, mfc=ORANGE, label="4 KiB socket buffers"),
                        dot(mec=BLUE, mfc=BLUE, label="other configurations"),
                        dot(mec=INK2, mfc=INK2, label="95% interval excludes 1"),
                        dot(mec=INK2, mfc="white", label="no difference (interval includes 1)")],
               loc="lower center", ncol=4, frameon=False, fontsize=7, handletextpad=0.3, columnspacing=1.4)
    fig.tight_layout(rect=(0, 0.05, 1, 1), h_pad=1.6)
    for e in ("pdf", "png"):
        fig.savefig("%s.%s" % (o.out, e), dpi=220, facecolor="white")

if __name__ == "__main__":
    main()
