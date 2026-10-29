#!/usr/bin/env bash
# [fixes] The first cut's witnesses (KAD-01 to KAD-10: the default run, --records, --routing) on upstream and on a
# rust-libp2p tree whose kad crate is a port (integration/prepare.py --fork), compared line by line; the timing-based
# BOOTSTRAP_TIMEOUT line left out. Usage: witnesses_first_cut.sh FORK_TREE [OUT=../out/witnesses-first-cut]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; B="$(cd "$G/.." && pwd)"
FORK="$1"; OUT="${2:-$B/out/witnesses-first-cut}"; mkdir -p "$OUT"
source "$G/env.sh"
[ -x "$B/target/integration/target/debug/kad-integration-witness" ] || python3 "$B/integration/prepare.py" > /dev/null
KAD_WITNESS_OBSERVE=1 python3 "$B/integration/prepare.py" --fork "$FORK" > /dev/null
# prepare.py writes the crate; it does not build it
(cd "$B/target/integration" && cargo build --quiet --offline) && (cd "$B/target/integration-port" && cargo build --quiet --offline) || exit 1
up="$B/target/integration/target/debug/kad-integration-witness"
port="$B/target/integration-port/target/debug/kad-integration-witness"
for side in upstream port; do
  exe=$up; [ $side = port ] && exe=$port
  { "$exe"; "$exe" --records; "$exe" --routing; } 2>&1 | grep -v BOOTSTRAP_TIMEOUT > "$OUT/$side.txt"
done
echo "upstream $(wc -l < "$OUT/upstream.txt") lines, port $(wc -l < "$OUT/port.txt") lines"
diff "$OUT/upstream.txt" "$OUT/port.txt" && echo "identical"
