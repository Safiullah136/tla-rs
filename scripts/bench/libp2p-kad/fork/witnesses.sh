#!/usr/bin/env bash
# [K5] Run the K2/K3 witnesses (KAD-04 D, KAD-11 to KAD-18) against the upstream crate and against the fork whose kad
# crate is the verified port, and compare their outputs line for line. Usage: witnesses.sh [OUT=../out/witnesses]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; B="$(cd "$G/.." && pwd)"; ROOT="$(cd "$B/../../.." && pwd)"
OUT="${1:-$B/out/witnesses}"; mkdir -p "$OUT"
source "$G/env.sh"
TAGS='^(JOB_INTERVAL|PENDING_TIMEOUT|REMOTE_TTL|KAD1[456]|CLIENT_MODE|LATE_REPLY|STALE_REPUBLISH)'
for w in job_interval pending_timeout remote_ttl k3_witnesses client_mode late_reply stale_republish; do
  LIBP2P_UPSTREAM="$ROOT/third_party/rust-libp2p" KAD_TARGET_SUFFIX=_k5up bash "$B/$w/run.sh" 2>&1 | grep -E "$TAGS" > "$OUT/$w.upstream.txt"
  LIBP2P_UPSTREAM="$B/out/fork/rust-libp2p" KAD_TARGET_SUFFIX=_fork bash "$B/$w/run.sh" 2>&1 | grep -E "$TAGS" > "$OUT/$w.fork.txt"
  if diff -q "$OUT/$w.upstream.txt" "$OUT/$w.fork.txt" >/dev/null; then r=same; else r=DIFFERENT; fi
  echo "$w: $r ($(wc -l < "$OUT/$w.fork.txt") lines)"
done
