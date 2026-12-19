#!/usr/bin/env bash
# Materialise the immutable libp2p reference without changing an existing checkout.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/libp2p-kad.lock"
DEST="$ROOT/third_party/rust-libp2p"
url= commit=
while IFS='=' read -r key value; do
    case "$key" in url) url="$value" ;; commit) commit="$value" ;; esac
done < "$LOCK"
if [[ -z "$url" || ! "$commit" =~ ^[0-9a-f]{40}$ ]]; then
    echo "invalid libp2p lock" >&2; exit 2
fi
if [[ ! -e "$DEST" ]]; then
    git clone --filter=blob:none "$url" "$DEST"
    git -C "$DEST" checkout --detach "$commit"
fi
if [[ "$(git -C "$DEST" rev-parse HEAD)" != "$commit" ]] ||
   [[ -n "$(git -C "$DEST" status --porcelain --untracked-files=no)" ]]; then
    echo "reference checkout differs from the pin; refusing to modify it" >&2
    exit 2
fi
printf 'rust-libp2p @ %s\n' "$commit"
