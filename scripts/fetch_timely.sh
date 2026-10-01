#!/usr/bin/env bash
# Materialise the pinned Timely reference checkout under third_party/timely.
# Idempotent: re-running re-pins to the commit in third_party/timely.lock.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/timely.lock"
DEST="$ROOT/third_party/timely"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q "$url" "$DEST"
fi
git -C "$DEST" fetch -q origin "$commit" 2>/dev/null || git -C "$DEST" fetch -q origin
git -C "$DEST" checkout -q "$commit"
echo "timely @ $(git -C "$DEST" rev-parse HEAD) ($(git -C "$DEST" describe --tags --always))"
