#!/usr/bin/env bash
# N6 port-vs-original smoltcp TCP benchmark (port-audit.md §6). One shared body (bench_common.rs)
# is compiled twice:
#   original: an unmodified copy of third_party/smoltcp with one module appended to
#             src/socket/tcp.rs (`pub mod nbench`, the body + env_orig.rs) and one example calling it,
#             built with cargo --release and the port's feature set;
#   port:     src/ports/smoltcp via `verus --compile --no-verify -C opt-level=3` (ghost erased).
# Both binaries run pinned to one core.
#   scripts/bench/smoltcp/perf/run.sh [VERUS] [CARGO]      env: BENCH_ONLY, BENCH_BYTES, BENCH_CORE
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
VERUS="${1:-${VERUS:-$HOME/.local/verus-shim/verus-1004}}"
CARGO="${2:-${CARGO:-cargo}}"
OUT="$HERE/out"; mkdir -p "$OUT"
CORE="${BENCH_CORE:-8}"
FEATURES="std alloc medium-ip proto-ipv4 proto-ipv6 socket-tcp socket-tcp-reno socket-tcp-cubic socket-tcp-pause-synack"

ORIG="$OUT/orig-smoltcp"
rm -rf "$ORIG"; cp -r "$ROOT/third_party/smoltcp" "$ORIG"
printf '\npub mod nbench {\n    #[path = "%s"]\n    pub mod env;\n    #[path = "%s"]\n    pub mod common;\n    pub fn main() { common::main() }\n}\n' \
    "$HERE/env_orig.rs" "$HERE/bench_common.rs" >> "$ORIG/src/socket/tcp.rs"
echo 'fn main() { smoltcp::socket::tcp::nbench::main() }' > "$ORIG/examples/nbench.rs"
printf '\n[[example]]\nname = "nbench"\n' >> "$ORIG/Cargo.toml"
echo "== building original (cargo release, features: $FEATURES)"
( cd "$ORIG" && "$CARGO" build --release --quiet --example nbench --no-default-features --features "$FEATURES" )
# A third build, "original+NT2": the original with only the port's congestion-controller dispatch
# (NT2, patch_nt2.py), to attribute the difference it makes.
NT2="$OUT/orig-nt2-smoltcp"
rm -rf "$NT2"; cp -r "$ORIG" "$NT2"; rm -rf "$NT2/target"
python3 "$HERE/patch_nt2.py" "$NT2"
echo "== building original+NT2 (cargo release)"
( cd "$NT2" && "$CARGO" build --release --quiet --example nbench --no-default-features --features "$FEATURES" )
echo "== building port (verus --compile --no-verify -C opt-level=3)"
( cd "$OUT" && "$VERUS" "$HERE/vbench.rs" --compile --no-verify -C opt-level=3 >/dev/null )

echo "== original"; taskset -c "$CORE" "$ORIG/target/release/examples/nbench" | tee "$OUT/original.csv"
echo "== original+NT2"; taskset -c "$CORE" "$NT2/target/release/examples/nbench" | tee "$OUT/original-nt2.csv"
echo "== port";     taskset -c "$CORE" "$OUT/vbench" | tee "$OUT/port.csv"
paste -d, <(cut -d, -f1,3,4 "$OUT/original.csv") <(cut -d, -f4 "$OUT/original-nt2.csv") <(cut -d, -f4 "$OUT/port.csv") | tail -n +2 \
    | sed '1i workload,metric,original,original+NT2,port' | column -s, -t | tee "$OUT/summary.txt"
