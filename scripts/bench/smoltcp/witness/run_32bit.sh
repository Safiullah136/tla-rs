#!/usr/bin/env bash
# Contract-audit witness TCP-18 (findings.md §5): Cubic on a 32-bit target. Runs witness.rs against an
# UNMODIFIED smoltcp checkout (copied; one test-only module line appended, as run.sh), built for
# i686-unknown-linux-musl with the `socket-tcp-cubic` feature.
# The target's standard library is the official `rust-std-<version>-i686-unknown-linux-musl` package,
# unpacked into a private sysroot (SYSROOT32, `<sysroot>/lib/rustlib/i686-unknown-linux-musl`), so the host
# toolchain is not modified; it links with the toolchain's `rust-lld` (musl is self-contained, no 32-bit
# C library is needed on the host). Needs a host kernel that runs 32-bit x86 binaries.
# Usage: SYSROOT32=<dir> run_32bit.sh <smoltcp checkout> [cargo test filter] [--release]
#        NATIVE=1 run_32bit.sh ...   the same run on the host's 64-bit target (the control)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
SRC="${1:-$ROOT/third_party/smoltcp}"
FILTER="${2:-witness_tcp18}"
PROFILE="${3:-}"
if [ -z "${NATIVE:-}" ]; then : "${SYSROOT32:?set SYSROOT32 to the unpacked i686-unknown-linux-musl sysroot}"; fi
LLD="$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cp -r "$SRC" "$WORK/smoltcp"
TGT="${NATIVE:+host target}"; TGT="${TGT:-i686-unknown-linux-musl}"
echo "smoltcp @ $(git -C "$WORK/smoltcp" rev-parse --short HEAD 2>/dev/null || echo '?') ($TGT)"
printf '\n#[cfg(test)]\n#[path = "%s"]\nmod witness;\n' "$HERE/witness.rs" >> "$WORK/smoltcp/src/socket/tcp.rs"
cd "$WORK/smoltcp"
if [ -n "${NATIVE:-}" ]; then
  cargo test $PROFILE --features socket-tcp-cubic --lib "$FILTER" -- --nocapture --test-threads=1 2>&1
else
  RUSTFLAGS="--sysroot $SYSROOT32 -C linker=$LLD -C linker-flavor=ld.lld" \
    cargo test $PROFILE --target i686-unknown-linux-musl --features socket-tcp-cubic --lib "$FILTER" -- --nocapture --test-threads=1 2>&1
fi | grep -E "^test |WITNESS|panicked|test result|^error" || true
