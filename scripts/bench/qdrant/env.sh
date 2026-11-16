# Environment for building and testing the pinned Qdrant (source this). Builds go to the RAM disk (root fills up;
# memory note machine-storage): one target per tree, one cargo home for the case.
export RUSTUP_HOME=/tmp/verus-test/rustup RUSTUP_TOOLCHAIN=1.98.1-x86_64-unknown-linux-gnu
export PATH="$RUSTUP_HOME/toolchains/$RUSTUP_TOOLCHAIN/bin:$PATH"
export CARGO_HOME="${QDRANT_CARGO_HOME:-/dev/shm/zihao-qdrant/cargo-home}"
export CARGO_TARGET_DIR="${QDRANT_TARGET:-/dev/shm/zihao-qdrant/target-pin}"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-32}"
