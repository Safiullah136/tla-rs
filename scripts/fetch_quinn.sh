#!/usr/bin/env bash
# Materialise the pinned quinn reference checkout under third_party/quinn.
# Idempotent: re-running re-pins to the commit in third_party/quinn.lock.
# Full history on purpose: the witnesses build the release tags of the lock (quinn-proto-0.11.18, -0.11.19).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/quinn.lock"
DEST="$ROOT/third_party/quinn"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q "$url" "$DEST"
fi
if [ "$(git -C "$DEST" rev-parse HEAD)" != "$commit" ]; then
    git -C "$DEST" fetch -q origin
    git -C "$DEST" checkout -q "$commit"
fi
echo "quinn @ $(git -C "$DEST" rev-parse HEAD) ($(git -C "$DEST" describe --tags --always 2>/dev/null || echo detached))"
