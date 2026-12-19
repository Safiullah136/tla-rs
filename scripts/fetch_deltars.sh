#!/usr/bin/env bash
# Materialise the pinned delta-rs reference checkout under third_party/delta-rs.
# Idempotent: re-running re-pins to the commit in third_party/delta-rs.lock.
# Shallow on purpose: the reference is read-only source for the DL-line port (docs/ghost-log/delta-rs/roadmap.md).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/delta-rs.lock"
DEST="$ROOT/third_party/delta-rs"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
tag=$(sed -n 's/^describe=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q --filter=blob:none "$url" "$DEST" 2>/dev/null \
        || git clone -q --depth 1 "$url" "$DEST"
fi
if [ "$(git -C "$DEST" rev-parse HEAD)" != "$commit" ]; then
    git -C "$DEST" fetch -q --depth 1 origin "$commit" 2>/dev/null || git -C "$DEST" fetch -q --depth 1 origin
    git -C "$DEST" checkout -q "$commit"
fi
echo "delta-rs @ $(git -C "$DEST" rev-parse HEAD) ($(git -C "$DEST" describe --tags --always 2>/dev/null || echo detached))"
