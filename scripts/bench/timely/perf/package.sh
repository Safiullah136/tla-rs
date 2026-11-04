#!/usr/bin/env bash
# [perf] Pack what a benchmark machine needs (docs/ghost-log/timely/perf.md): the examples of the original and of
# the fork (release builds from make_fork.sh's OUT and an original checkout, same toolchain), the driver and the
# summary, and the commits they come from. Usage: package.sh ORIG_TIMELY FORK_TIMELY OUT.tgz
set -euo pipefail
ORIG="${1:?}"; FORK="${2:?}"; OUT="${3:?}"
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
D="$(mktemp -d)/tperf"; mkdir -p "$D/orig" "$D/fork" "$D/scripts"
for e in exchange pagerank bfs hashjoin unionfind barrier event_driven openloop; do
  cp "$ORIG/target/release/examples/$e" "$D/orig/"; cp "$FORK/target/release/examples/$e" "$D/fork/"
done
cp "$HERE/run_bench.py" "$HERE/summarize.py" "$D/scripts/"
git -C "$ROOT" rev-parse HEAD > "$D/COMMIT"
git -C "$ROOT/third_party/timely" rev-parse HEAD > "$D/ORIGINAL"
cat > "$D/machine.sh" <<'M'
#!/usr/bin/env bash
# what the machine is: kernel, CPU, memory, frequency governor, load
uname -a; lsb_release -ds 2>/dev/null; lscpu; free -g; nproc
cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || echo "no cpufreq governor exposed"
uptime
M
chmod +x "$D/machine.sh" "$D/scripts/"*.py
tar -C "$(dirname "$D")" -czf "$OUT" tperf
echo "packed $(du -h "$OUT" | cut -f1): $OUT"
