#!/usr/bin/env bash
# Materialise the pinned openraft reference checkout under third_party/openraft.
# Idempotent: re-running re-pins to the commit in third_party/openraft.lock.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/openraft.lock"
DEST="$ROOT/third_party/openraft"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone -q "$url" "$DEST"
fi
git -C "$DEST" fetch -q origin "$commit" 2>/dev/null || git -C "$DEST" fetch -q origin
git -C "$DEST" checkout -q "$commit"
echo "openraft @ $(git -C "$DEST" rev-parse HEAD) ($(git -C "$DEST" describe --tags --always))"

# crates.io releases, each checked against the pinned sha256 and extracted to
# third_party/<crate>/: quorum-set (part of the verified region), validit and
# display-more (seeded into the port's shims).
fetch_crate() {   # <crate name> <lock key prefix>
    local name="$1" key="$2"
    local v s dest tmp
    v=$(sed -n "s/^${key}_version=//p" "$LOCK")
    s=$(sed -n "s/^${key}_sha256=//p" "$LOCK")
    dest="$ROOT/third_party/$name"
    tmp=$(mktemp)
    curl -sSL -o "$tmp" "https://static.crates.io/crates/${name}/${name}-${v}.crate"
    echo "${s}  ${tmp}" | sha256sum -c --quiet
    rm -rf "$dest"; mkdir -p "$dest"
    tar -xzf "$tmp" -C "$dest" --strip-components=1
    rm -f "$tmp"
    echo "$name @ ${v} (sha256 ok) -> third_party/$name"
}
fetch_crate quorum-set quorum_set
fetch_crate validit validit
fetch_crate display-more display_more
