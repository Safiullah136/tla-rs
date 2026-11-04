#!/usr/bin/env bash
# Materialise the pinned TiKV reference checkout under third_party/tikv.
# Idempotent: re-running re-pins to the commit in third_party/tikv.lock.
# Shallow on purpose: the reference is read-only source for the T-line port
# (the boundary study reads it; the port is measured against it).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/tikv.lock"
DEST="$ROOT/third_party/tikv"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
tag=$(sed -n 's/^describe=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q --depth 1 --branch "$tag" "$url" "$DEST"
fi
if [ "$(git -C "$DEST" rev-parse HEAD)" != "$commit" ]; then
    git -C "$DEST" fetch -q --depth 1 origin "$commit" 2>/dev/null || git -C "$DEST" fetch -q --depth 1 origin
    git -C "$DEST" checkout -q "$commit"
fi
echo "tikv @ $(git -C "$DEST" rev-parse HEAD) ($(git -C "$DEST" describe --tags --always))"
