# Mako's Raft core

`core/` is the Raft core of Mako, copied unchanged from the Mako repository
(`src/deptran/raft/core/`, branch `verus-raft`, commit `459c87c83`). It is a
crate of its own, not a module of tla-rs: the main crate's build does not
compile it.

- **Verify**: `./verify.sh [--verus PATH]` (else `VERUS_PATH`, else `verus` on
  `PATH`; Verus 0.2026.10.12.4bfc2b4). It rebuilds the spec the core is proved
  against (this repository at `1bb2f142`, `main` at `6ae41008` plus the library's group lemmas, plus `spec/patches/`, checked file by
  file against `spec/SPEC_VERSION.toml`), then runs Verus on the core.
  Expected: `394 verified, 0 errors`, then the three A16 checks: `trusted.txt` lists every trusted
  item (`blocks_for`, `value_view`, `axiom_value_view_clone`), the generated `surface/scope_gen.rs` /
  `views_gen.rs` match their schemas, and the audit surface is within `docs/ghost-log/mako/audit-surface.md`
  (a second Verus run without verification dumps the VIR for it; `AUDIT_SURFACE=0` skips it).
- **The audit surface** (A16, 2026-10-17): `core/src/surface/` holds the definitions a reviewer reads
  (views, the per-event premises, `ginv`, the output bindings), `trusted.txt` what is taken on faith;
  `docs/ghost-log/mako/roadmap.md` §7.
- **Negative controls**: `SPEC_EXPORT_DIR=... NEGATIVE_JOBS=2 python3 negative.py --verus PATH`
  (each confirmed bug put back must fail; `NEGATIVE_JOBS` caps the parallel
  Verus runs, default all at once).
- **Build and test**: `cd core && cargo test` (the ghost code is erased). The
  ignored test `b17_round_end` is Finding 1's witness:
  `cargo test --test b17_round_end -- --ignored` fails until it is fixed.

The case study's documents are in `docs/ghost-log/mako/`.
