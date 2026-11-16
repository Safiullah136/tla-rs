#!/usr/bin/env bash
# Materialise the pinned Qdrant reference checkout under third_party/qdrant.
# Idempotent: re-running re-pins to the commit in third_party/qdrant.lock.
# Blobless clone: the history is kept (upstream searches, bisects), file contents are fetched on demand.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/qdrant.lock"
DEST="$ROOT/third_party/qdrant"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q --filter=blob:none --no-checkout "$url" "$DEST"
fi
if [ "$(git -C "$DEST" rev-parse -q --verify HEAD 2>/dev/null || true)" != "$commit" ]; then
    git -C "$DEST" cat-file -e "$commit^{commit}" 2>/dev/null || git -C "$DEST" fetch -q origin
    git -C "$DEST" checkout -q --detach "$commit"
fi
echo "qdrant @ $(git -C "$DEST" rev-parse HEAD)"
