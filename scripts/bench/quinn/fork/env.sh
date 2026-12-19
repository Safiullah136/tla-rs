# [Q6] Toolchain for building the fork: the rustc of the Verus release the port verifies with (1018: 1.99.1), a
# private CARGO_HOME, and a target directory off the root disk (/dev/shm). Source it.
_D="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TC=1.99.1-x86_64-unknown-linux-gnu
export RUSTUP_HOME=/tmp/verus-test/rustup RUSTUP_TOOLCHAIN=$TC
export CARGO_HOME="${FORK_CARGO_HOME:-$_D/../out/fork-cargo-home}"
export CARGO_TARGET_DIR="${FORK_TARGET:-/dev/shm/zihao-quinn-fork-target}"
export PATH=$RUSTUP_HOME/toolchains/$TC/bin:$PATH
export LD_LIBRARY_PATH="$RUSTUP_HOME/toolchains/$TC/lib"
