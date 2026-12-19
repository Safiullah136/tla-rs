#!/usr/bin/env bash
# [D5 probe] Random dataflows under the monitors (probe_patch.py), on the original and on the fork.
# Usage: probe.sh WORK_DIR [SEED_FROM=0] [SEED_TO=400]
#   WORK_DIR/orig: a copy of third_party/timely; WORK_DIR/fork: make_fork.sh's output; both patched.
# Reports: monitor violations and stalls per side; runs whose outputs differ between the original
# and the fork; runs whose outputs differ between in-process (typed) and binary communication.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
W="${1:?work dir}"; FROM="${2:-0}"; TO="${3:-400}"
if [ ! -d "$W/orig" ]; then
  mkdir -p "$W"; cp -r "$ROOT/third_party/timely" "$W/orig"; rm -rf "$W/orig/target"
  "$ROOT/scripts/bench/timely/fork/make_fork.sh" "$W/fork" > /dev/null
  python3 "$HERE/probe_patch.py" "$W/orig/timely" orig; python3 "$HERE/probe_patch.py" "$W/fork/timely/timely" fork
fi
cp "$HERE/probe_random.rs" "$W/orig/timely/examples/"; cp "$HERE/probe_random.rs" "$W/fork/timely/timely/examples/"
( cd "$W/orig/timely" && cargo build --release --example probe_random --quiet 2>&1 | grep -E "^error" )
( cd "$W/fork/timely/timely" && cargo build --release --example probe_random --quiet 2>&1 | grep -E "^error" )
"$W/orig/target/release/examples/probe_random" "$FROM" "$TO" > "$W/orig.txt" 2> "$W/orig.err"
"$W/fork/timely/target/release/examples/probe_random" "$FROM" "$TO" > "$W/fork.txt" 2> "$W/fork.err"
key() { awk '{print $2, $3, $5, $7, $9, $11, $13}' "$1" | sed -E 's#([0-9]+)/[0-9]+#\1#g'; }
for side in orig fork; do
  f="$W/$side.txt"
  echo "== $side: $(wc -l < "$f") runs; frontier violations $(awk '{split($9,a,"/"); s+=a[1]} END {print s}' "$f"); seq violations $(awk '{split($11,a,"/"); s+=a[1]} END {print s}' "$f"); stalled runs $(awk '$13>0' "$f" | wc -l); stderr lines $(wc -l < "$W/$side.err")"
  echo "   typed vs binary communication, differing digests: $(awk '{c[$2" "$3]=$7} END {n=0; for (k in c) {split(k,a," "); if (a[2] ~ /binary/) {t=a[1]" process-"substr(a[2],8); if (c[t] != c[k]) n++}} print n}' "$f")"
done
echo "original vs fork, differing runs: $(diff <(key "$W/orig.txt") <(key "$W/fork.txt") | grep -c '^<')"
