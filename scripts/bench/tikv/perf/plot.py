#!/usr/bin/env python3
"""[TiKV perf] The figure of docs/ghost-log/tikv/perf.md §6, from cluster.py's CSV.

  plot.py runs.csv --out DIR      (writes DIR/perf-ratios.{pdf,png})

perf-ratios: every configuration (workload x client threads) as the build's throughput relative to b0, the median of
the ratios paired by repetition with summarize.py's bootstrap 95% interval (filled: the interval excludes 1), and each
repetition's ratio as a small open mark; sysbench through TiDB on the left, go-ycsb on TiKV's transactional API on
the right. Above 1 the build is faster.
"""
import argparse, os, sys, statistics as st
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize import boot_ci, load, ratios, sort_key

PORT = "#2a78d6"  # categorical slot 1 (the raft-rs study's port colour)
INK, INK2, GRID = "#0b0b0b", "#52514e", "#dcdbd6"
LABELS = {"oltp_point_select": "point select", "oltp_read_write": "read/write", "oltp_update_index": "update index",
          "workloada": "A 50/50", "workloadb": "B 95/5", "workloadc": "C reads", "workloadf": "F read-mod-write"}


def axes_style(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(INK2); ax.spines[s].set_linewidth(0.6)
    ax.tick_params(labelsize=7, colors=INK2, length=2)
    ax.yaxis.grid(True, color=GRID, lw=0.6); ax.set_axisbelow(True)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("csv"); a.add_argument("--out", required=True); a.add_argument("--build", default="b1core")
    o = a.parse_args()
    by = load([o.csv])
    panels = [("SB", "tps", "sysbench through TiDB (pessimistic): transactions/s"),
              ("YCSB", "total_ops", "go-ycsb on TiKV's transactional API (optimistic): operations/s")]
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"width_ratios": [3, 4]}, sharey=True)
    for ax, (exp, key, title) in zip(axes, panels):
        axes_style(ax)
        keys = sorted((k for k in by if k[0] == exp), key=sort_key)
        xs, ticks, groups, x = [], [], [], 0
        last = None
        for k in keys:
            wl, t = k[1].split()
            if last is not None and wl != last:
                x += 0.8
            if wl != last:
                groups.append((wl, x))
            last = wl
            rs = ratios(by[k], o.build, key)
            m, (lo, hi) = st.median(rs), boot_ci(rs)
            sig = not (lo <= 1 <= hi)
            ax.vlines(x, lo, hi, color=PORT, lw=1.4, zorder=2)
            ax.plot(x, m, "o", ms=5, color=PORT, mfc=PORT if sig else "white", mew=1.4, zorder=3)
            ax.plot([x + 0.22] * len(rs), rs, "o", ms=2.5, mfc="none", mec=INK2, mew=0.6, zorder=2)
            xs.append(x); ticks.append(t.split("=")[1]); x += 1
        ax.axhline(1, color=INK2, lw=0.8, zorder=1)
        ax.set_xticks(xs); ax.set_xticklabels(ticks)
        for wl, gx in groups:
            ax.annotate(LABELS.get(wl, wl), (gx + 1, 0), xycoords=("data", "axes fraction"), xytext=(0, -22),
                        textcoords="offset points", ha="center", fontsize=7, color=INK)
        ax.set_title(title, fontsize=7.5, color=INK, loc="left")
        ax.set_xlim(min(xs) - 0.6, max(xs) + 0.8)
    axes[0].set_ylabel("%s / b0 (above 1: faster)" % o.build, fontsize=7, color=INK2)
    hs = [Line2D([], [], color=PORT, marker="o", ms=5, mfc=PORT, lw=1.4, label="median ratio, 95% interval excludes 1"),
          Line2D([], [], color=PORT, marker="o", ms=5, mfc="white", mew=1.4, lw=1.4, label="median ratio, no difference"),
          Line2D([], [], ls="none", marker="o", ms=2.5, mfc="none", mec=INK2, mew=0.6, label="one repetition")]
    fig.legend(handles=hs, loc="lower center", ncol=3, frameon=False, fontsize=7)
    fig.suptitle("TiKV v8.5.8, three nodes: the port's transaction core (%s) against stock (b0); x: client threads"
                 % o.build, fontsize=8.5, color=INK, x=0.01, ha="left")
    fig.tight_layout(rect=(0, 0.08, 1, 0.95))
    for e in ("pdf", "png"):
        fig.savefig(os.path.join(o.out, "perf-ratios.%s" % e), dpi=220, facecolor="white")


if __name__ == "__main__":
    main()
