#!/usr/bin/env python3
"""[TiKV perf] The figures of docs/ghost-log/tikv/perf.md §6, from cluster.py's CSV.

  plot.py runs.csv --out DIR [--builds b1core,b1] [--metric throughput|cpu] [--name perf-ratios]
                                                          (writes DIR/NAME.{pdf,png})

Every configuration (workload x client threads) as each build's value relative to b0: the median of the ratios
paired by repetition with summarize.py's bootstrap 95% interval (filled: the interval excludes 1), and each
repetition's ratio as a small open mark; sysbench through TiDB on the left, go-ycsb on TiKV's transactional API on
the right; one colour per build, side by side. `throughput`: transactions or operations per second (above 1: the
build is faster). `cpu`: TiKV's CPU per transaction or operation (summarize.py's cpu_us_per_op; above 1: the build
spends more), from run 3 on.
"""
import argparse, os, sys, statistics as st
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize import CPU, boot_ci, load, ratios, sort_key

COLOURS = ["#2a78d6", "#eb6834", "#1baf7a"]  # categorical slots 1-3 (slot 1: the raft-rs study's port colour)
INK, INK2, GRID = "#0b0b0b", "#52514e", "#dcdbd6"
LABELS = {"oltp_point_select": "point select", "oltp_read_write": "read/write", "oltp_update_index": "update index",
          "workloada": "A 50/50", "workloadb": "B 95/5", "workloadc": "C reads", "workloadf": "F read-mod-write"}
NAMES = {"b1core": "B1-core (decision core)", "b1": "B1 (verified scheduler)", "b3": "B3 (B1 + verified raft-rs)"}
METRIC = {"throughput": ({"SB": "tps", "YCSB": "total_ops"}, "throughput / b0 (above 1: faster)"),
          "cpu": ({"SB": CPU[0], "YCSB": CPU[0]}, "TiKV CPU per op / b0 (above 1: more)")}


def axes_style(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(INK2); ax.spines[s].set_linewidth(0.6)
    ax.tick_params(labelsize=7, colors=INK2, length=2)
    ax.yaxis.grid(True, color=GRID, lw=0.6); ax.set_axisbelow(True)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("csv"); a.add_argument("--out", required=True); a.add_argument("--builds", default="b1core")
    a.add_argument("--metric", choices=sorted(METRIC), default="throughput"); a.add_argument("--name", default="perf-ratios")
    o = a.parse_args()
    by = load([o.csv])
    builds = o.builds.split(",")
    keys_of, sense = METRIC[o.metric]
    panels = [("SB", "sysbench via TiDB (pessimistic)"),
              ("YCSB", "go-ycsb on the TiKV txn API (optimistic)")]
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 2.9), gridspec_kw={"width_ratios": [3, 4]}, sharey=True)
    w = {1: 0.0, 2: 0.32, 3: 0.26}.get(len(builds), 0.22)
    for ax, (exp, title) in zip(axes, panels):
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
            for i, b in enumerate(builds):
                bx = x + (i - (len(builds) - 1) / 2) * w
                rs = ratios(by[k], b, keys_of[exp])
                m, (lo, hi) = st.median(rs), boot_ci(rs)
                sig = not (lo <= 1 <= hi)
                c = COLOURS[i]
                ax.vlines(bx, lo, hi, color=c, lw=1.4, zorder=2)
                ax.plot(bx, m, "o", ms=4.5, color=c, mfc=c if sig else "white", mew=1.3, zorder=3)
                ax.plot([bx + 0.12] * len(rs), rs, "o", ms=2.2, mfc="none", mec=INK2, mew=0.5, zorder=2)
            xs.append(x); ticks.append(t.split("=")[1]); x += 1 + (0.3 if len(builds) > 1 else 0)
        ax.axhline(1, color=INK2, lw=0.8, zorder=1)
        ax.set_xticks(xs); ax.set_xticklabels(ticks)
        for wl, gx in groups:
            gxs = [xx for xx in xs if xx >= gx][:3]
            ax.annotate(LABELS.get(wl, wl), (sum(gxs) / len(gxs), 0), xycoords=("data", "axes fraction"),
                        xytext=(0, -22), textcoords="offset points", ha="center", fontsize=7, color=INK)
        ax.set_title(title, fontsize=7.5, color=INK, loc="left")
        ax.set_xlim(min(xs) - 0.7, max(xs) + 0.8)
    axes[0].set_ylabel(sense, fontsize=7, color=INK2)
    hs = []
    for i, b in enumerate(builds):
        hs.append(Line2D([], [], color=COLOURS[i], marker="o", ms=4.5, mfc=COLOURS[i], lw=1.4, label=NAMES.get(b, b)))
    hs += [Line2D([], [], color=INK2, marker="o", ms=4.5, mfc="white", mew=1.3, lw=1.4,
                  label="open: 95% interval includes 1 (no difference)"),
           Line2D([], [], ls="none", marker="o", ms=2.2, mfc="none", mec=INK2, mew=0.5, label="one repetition")]
    fig.legend(handles=hs, loc="lower center", ncol=len(hs), frameon=False, fontsize=7)
    fig.suptitle("TiKV v8.5.8, three nodes: the port's builds against stock (b0), median ratio with 95% interval; "
                 "x: client threads", fontsize=8, color=INK, x=0.01, ha="left")
    fig.tight_layout(rect=(0, 0.08, 1, 0.95))
    for e in ("pdf", "png"):
        fig.savefig(os.path.join(o.out, "%s.%s" % (o.name, e)), dpi=220, facecolor="white")


if __name__ == "__main__":
    main()
