#!/usr/bin/env bash
# [perf] Build the study's six binaries (docs/ghost-log/smoltcp/perf.md): for the original (third_party/smoltcp at
# the pin, unmodified) and the fork (fork/make_fork.sh: the verified port in its place), the same three programs:
#   nbench              S1, the socket alone (s1.rs with env_orig.rs, a child module of socket::tcp in both);
#   loopback_benchmark  S2, upstream's example, made configurable by patch_examples.py;
#   benchmark           S3, upstream's example against Linux over TAP, likewise.
# One toolchain for both (fork/env.sh: Verus's rustc), upstream's release profile, one feature set: the port's
# plus what the examples need. Then OUT/pkg holds orig/* and fork/*, the scripts, and COMMIT.
#   build.sh OUT        env: FORK_CARGO_HOME (an offline cargo home with vstd and the examples' crates)
set -euo pipefail
H="$(cd "$(dirname "$0")" && pwd)"; G="$H/../fork"; ROOT="$(cd "$H/../../../.." && pwd)"
OUT="$(mkdir -p "${1:?OUT}" && cd "$1" && pwd)"
FEATURES="std alloc log medium-ethernet medium-ip medium-ieee802154 proto-ipv4 proto-ipv6 socket-tcp socket-tcp-reno socket-tcp-cubic socket-tcp-pause-synack phy-tuntap_interface socket-raw socket-udp"
EXAMPLES="nbench loopback_benchmark benchmark"

rm -rf "$OUT/orig" "$OUT/fork" "$OUT/smoltcp" "$OUT/pkg"
cp -r "$ROOT/third_party/smoltcp" "$OUT/orig"; rm -rf "$OUT/orig/.git" "$OUT/orig/target"
bash "$G/make_fork.sh" "$OUT" >/dev/null; mv "$OUT/smoltcp" "$OUT/fork"

source "$G/env.sh"
for side in orig fork; do
    C="$OUT/$side"
    printf '\n/// [perf S1] the socket alone (scripts/bench/smoltcp/perf/s1.rs)\npub mod nbench {\n    #[path = "%s"]\n    pub mod env;\n    #[path = "%s"]\n    pub mod s1;\n    pub fn main() { s1::main() }\n}\n' \
        "$H/env_orig.rs" "$H/s1.rs" >> "$C/src/socket/tcp.rs"
    echo 'fn main() { smoltcp::socket::tcp::nbench::main() }' > "$C/examples/nbench.rs"
    printf '\n[[example]]\nname = "nbench"\n' >> "$C/Cargo.toml"
    python3 "$H/patch_examples.py" "$C" >/dev/null
    ( cd "$C" && cargo build --release --offline --quiet --no-default-features --features "$FEATURES" \
        $(for e in $EXAMPLES; do echo --example $e; done) )
    mkdir -p "$OUT/pkg/$side"
    for e in $EXAMPLES; do cp "$C/target/release/examples/$e" "$OUT/pkg/$side/$e"; done
done
mkdir -p "$OUT/pkg/scripts"; cp "$H"/*.py "$H"/*.sh "$OUT/pkg/scripts/"
echo "$(git -C "$ROOT" rev-parse HEAD)$(git -C "$ROOT" diff --quiet HEAD -- src scripts/bench/smoltcp || echo '+dirty')" > "$OUT/pkg/COMMIT"
echo "built: $OUT/pkg ($(cat "$OUT/pkg/COMMIT"))"; ls -l "$OUT/pkg/orig" "$OUT/pkg/fork"
