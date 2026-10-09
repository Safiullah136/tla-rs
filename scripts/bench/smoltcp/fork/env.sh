# [N6, as Timely D5] Toolchain for building the fork: Verus's rustc (the toolchain vstd is built for) with a private
# CARGO_HOME (the shared /tmp/verus-test/cargo registry had a broken extract). Source it.
_D="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TC=1.98.1-x86_64-unknown-linux-gnu
export RUSTUP_HOME=/tmp/verus-test/rustup RUSTUP_TOOLCHAIN=$TC
export CARGO_HOME="${FORK_CARGO_HOME:-$_D/out/cargo-home}"
export PATH=$RUSTUP_HOME/toolchains/$TC/bin:$PATH
export LD_LIBRARY_PATH="$RUSTUP_HOME/toolchains/$TC/lib"
