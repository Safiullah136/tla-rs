#!/usr/bin/env bash
# N5 witnesses (docs/ghost-log/smoltcp/findings.md): run `witness.rs` against an UNMODIFIED smoltcp
# checkout. The checkout is copied to a scratch directory and gets exactly one line appended to
# src/socket/tcp.rs, a test-only child module (`#[cfg(test)] #[path = ...] mod witness;`); no
# library code changes.
# Usage: run.sh <smoltcp checkout> [cargo test filter]   (default checkout: third_party/smoltcp)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
SRC="${1:-$ROOT/third_party/smoltcp}"
FILTER="${2:-witness}"
PROFILE="${3:-}"   # "--release" for the release-build witnesses
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cp -r "$SRC" "$WORK/smoltcp"
echo "smoltcp @ $(git -C "$WORK/smoltcp" rev-parse --short HEAD 2>/dev/null || echo '?')"
printf '\n#[cfg(test)]\n#[path = "%s"]\nmod witness;\n' "$HERE/witness.rs" >> "$WORK/smoltcp/src/socket/tcp.rs"
cd "$WORK/smoltcp"
cargo test $PROFILE --lib "$FILTER" -- --nocapture --test-threads=1 2>&1 | grep -E "^test |WITNESS|panicked|test result|^error|^warning: unused" || true
