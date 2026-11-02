#!/usr/bin/env bash
# [perf S1] Instruction counts (docs/ghost-log/smoltcp/perf.md §2): each S1 configuration below under callgrind, for
# both builds. Deterministic, so one run each and any machine: it separates extra work from code layout.
# Prints CSV: build,config,segments,total Ir per segment,process Ir per segment,dispatch Ir per segment
# (process / dispatch inclusive: callgrind_annotate splits a function by the source file of its inlined lines, so the
# lines of `<smoltcp::socket::tcp::Socket>::process` / `::dispatch::<..>` are summed; callees are included).
#   icount.sh PKG [OUT_DIR]
set -eu
PKG="$(cd "${1:?PKG}" && pwd)"; OUT="${2:-$PKG/icount}"; mkdir -p "$OUT"
CONFIGS=(
  "MODE=bulk MTU=1500 BUF=65536 WRITE=1460 BYTES=67108864"
  "MODE=bulk MTU=9000 BUF=1048576 WRITE=65536 BYTES=67108864"
  "MODE=bulk MTU=576 BUF=4096 WRITE=64 BYTES=16777216"
  "MODE=bulk MTU=1500 BUF=4096 WRITE=1460 BYTES=67108864"
  "MODE=bulk MTU=9000 BUF=4096 WRITE=1460 BYTES=67108864"
  "MODE=rr MTU=1500 BUF=65536 MSG=64 COUNT=100000"
  "MODE=rr MTU=1500 BUF=65536 MSG=16384 COUNT=10000"
)
echo "build,config,segments,ir_per_seg,process_ir_per_seg,dispatch_ir_per_seg"
for cfg in "${CONFIGS[@]}"; do
  for b in orig fork; do
    tag=$(echo "$b $cfg" | tr ' =' '_-')
    line=$(env $cfg valgrind --tool=callgrind --callgrind-out-file="$OUT/$tag.cg" "$PKG/$b/nbench" 2>/dev/null | grep '^CSV,')
    segs=$(echo "$line" | cut -d, -f14)
    ann=$(callgrind_annotate --inclusive=yes --threshold=100 "$OUT/$tag.cg" 2>/dev/null)
    total=$(echo "$ann" | awk '/PROGRAM TOTALS/ {gsub(",","",$1); print $1; exit}')
    incl() { echo "$ann" | awk -v f="Socket>::$1" '{ i = index($0, f); if (i == 0) next; r = substr($0, i + length(f), 3);
        if (r == "::<" || r ~ /^ \[/ || r == "") { gsub(",", "", $1); s += $1 } } END { print s + 0 }'; }
    p=$(incl process); d=$(incl dispatch)
    python3 -c "print('%s,%s,%s,%.1f,%.1f,%.1f' % ('$b', '$cfg', $segs, $total/$segs, $p/$segs, $d/$segs))"
  done
done
