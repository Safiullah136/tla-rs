# Mako's Raft core

`core/` is the Raft core of Mako, copied unchanged from the Mako repository
(`src/deptran/raft/core/`, branch `verus-raft`, commit `459c87c83`). It is a
crate of its own, not a module of tla-rs: the main crate's build does not
compile it.

- **Verify**: `./verify.sh [--verus PATH]` (else `VERUS_PATH`, else `verus` on
  `PATH`; Verus 0.2026.08.02.b677dd5). It rebuilds the spec the core is proved
  against (this repository at `d7e04ed7` plus `spec/patches/`, checked file by
  file against `spec/SPEC_VERSION.toml`), then runs Verus on the core.
  Expected: `387 verified, 0 errors`, trusted `blocks_for`.
- **Build and test**: `cd core && cargo test` (the ghost code is erased). The
  ignored test `b17_round_end` is Finding 1's witness:
  `cargo test --test b17_round_end -- --ignored` fails until it is fixed.

The case study's documents are in `docs/ghost-log/mako/`.
