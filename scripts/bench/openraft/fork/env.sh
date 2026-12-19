# [O6 fork] Toolchain for the plain cargo build of the fork: Verus's rustc (the toolchain vstd at the
# pinned revision is built for), as the Timely fork uses. Source it.
TC=1.98.1-x86_64-unknown-linux-gnu
export RUSTUP_HOME=/tmp/verus-test/rustup RUSTUP_TOOLCHAIN=$TC
export PATH=$RUSTUP_HOME/toolchains/$TC/bin:$PATH
export LD_LIBRARY_PATH="$RUSTUP_HOME/toolchains/$TC/lib"
