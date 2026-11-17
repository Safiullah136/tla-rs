#!/usr/bin/env bash
# End-to-end witnesses of D1/D2 with the released Python package (findings.md). Starts moto's S3 server and
# fault_proxy.py, runs scenarios.py, then stops both (by PID).
# Usage: run_e2e.sh <venv with deltalake, pyarrow, moto[server]> [scenario ...]
#   PORT  base port (default 18731; the server gets PORT, the proxy PORT+1)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VENV="${1:?venv}"; shift
PORT="${PORT:-18731}"
"$VENV/bin/moto_server" -H 127.0.0.1 -p "$PORT" >/dev/null 2>&1 &
SERVER_PID=$!
"$VENV/bin/python" -I "$HERE/fault_proxy.py" "$((PORT + 1))" "127.0.0.1:$PORT" &
PROXY_PID=$!
trap 'kill $SERVER_PID $PROXY_PID 2>/dev/null || true' EXIT
for _ in $(seq 100); do
  curl -s -o /dev/null "http://127.0.0.1:$PORT/" && curl -s -o /dev/null "http://127.0.0.1:$((PORT + 1))/__ctl/state" && break
  sleep 0.1
done
"$VENV/bin/python" -I "$HERE/scenarios.py" "$((PORT + 1))" "$PORT" "$@"
