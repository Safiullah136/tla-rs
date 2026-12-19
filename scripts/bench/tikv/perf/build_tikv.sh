#!/usr/bin/env bash
# [TiKV perf] Build tikv-server v8.5.8 on Verus's rustc (docs/ghost-log/tikv/perf.md §1). Every build of the study
# (B0 stock, B1 verified transactions, ...) goes through this script so that they differ only in the sources.
# Run on an Ubuntu 24.04 build machine (a release build needs about 40 GB of disk and 30 minutes on 32 vCPUs).
#
#   build_tikv.sh setup                 # packages, rustup with 1.99.1, the TiKV sources at the pin (~/tikv)
#   build_tikv.sh build SRC TARGET      # make release in SRC with CARGO_TARGET_DIR=TARGET
#
# What it takes to build v8.5.8 (pinned to nightly-2026-01-30) on rustc 1.99.1, found 2026-11-03:
#   - TIKV_FRAME_POINTER=0: the default release rebuilds std (-Z build-std) and passes `--out-dir`, which 1.99's
#     cargo renamed; the frame pointers serve profiling only;
#   - RUSTC_BOOTSTRAP limited to the crates that use nightly features (TiKV's own, raft-engine, librocksdb_sys,
#     tokio_futures): set globally, rustix 0.36's build script switches on internal attributes 1.99 no longer has;
#   - GCC 11 for C and C++: grpcio-sys's bundled abseil (2021) does not compile with GCC 13 (<cstdint>);
#   - libgflags-dev for titan's CMake;
#   - tikv-compat-1.99.patch: `BorrowedBuf<'_>` gained an element type (`BorrowedBuf<'_, u8>`).
set -euo pipefail
TIKV_COMMIT=a1fdd6a59bb9c8a282c15677e1894501a52425cf   # v8.5.8, third_party/tikv.lock
TC=1.99.1                                              # the rustc of Verus 0.2026.10.18 (verus-1018)
NIGHTLY_CRATES="api_version,backup,backup_stream,cdc,cloud,codec,compact_log_backup,engine_traits,error_code,\
file_system,in_memory_engine,raftstore,raftstore_v2,resolved_ts,resource_control,resource_metering,server,\
sst_importer,tidb_query_aggr,tidb_query_codegen,tidb_query_common,tidb_query_datatype,tidb_query_executors,\
tidb_query_expr,tikv,tikv_server,tikv_alloc,tikv_kv,tikv_util,txn_types,raft_engine,librocksdb_sys,\
tokio_futures,rocksdb"
HERE="$(cd "$(dirname "$0")" && pwd)"
case "${1:-}" in
setup)
  sudo apt-get update -q
  sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -q build-essential cmake clang pkg-config libssl-dev perl \
    python3 unzip git curl zlib1g-dev gcc-11 g++-11 libgflags-dev
  curl -sSf https://sh.rustup.rs | sh -s -- -y --no-modify-path --default-toolchain none --profile minimal
  . ~/.cargo/env
  rustup toolchain install $TC --profile minimal --component rust-src
  git clone -q https://github.com/tikv/tikv.git ~/tikv && git -C ~/tikv checkout -q $TIKV_COMMIT
  git -C ~/tikv apply "$HERE/tikv-compat-1.99.patch"
  ;;
build)
  SRC="$2"; TARGET="$3"; EXTRA="${4:-}"
  . ~/.cargo/env
  cd "$SRC"
  env CC=gcc-11 CXX=g++-11 TIKV_FRAME_POINTER=0 RUSTUP_TOOLCHAIN=$TC RUSTC_BOOTSTRAP="$NIGHTLY_CRATES${EXTRA:+,$EXTRA}" \
    CARGO_TARGET_DIR="$TARGET" make release
  "$TARGET/release/tikv-server" --version
  ;;
*) echo "usage: $0 setup | build SRC TARGET [EXTRA_NIGHTLY_CRATES]"; exit 2 ;;
esac
