# Original Jetpack TLA+ specs (reference only, not input)

2026-09-26 provenance check: all three files match upstream commit
`c03e318ec355b11edd42aac56c68d0765f88d1d2` byte for byte. The new global
recovery, agreement, execution-consistency and conditional linearizability proofs are documented in
[Jetpack proof report](../non-bft-consensus/jetpack.md). They are separate from
the historical R1 slice described below and do not establish a refinement of
these reference files.

These three files were copied from `stonysystems/jetpack@jetpack:tla/`. They are the original **TLC model-checking** specs:
- `jetpack.tla` — the recovery layer itself (808 lines)
- `base_raft.tla` — the base-protocol interface (652 lines)
- `jetpack_raft_composition.tla` — the composition module (437 lines)

**They are here only as a reference for the R1 single-process rewrite.** They are written in the "global multi-server arrays + `INSTANCE` composition" style and **cannot** be fed directly to the `tla+2tlars` front end of tla-rs (see `docs/dev/jetpack_verus_feasibility.md` for why).

The **output** of R1 is a hand-written **single-process Verus spec**, which will live in `src/protocol/Jetpack/` (mirroring `src/protocol/Paxos/`), **not in this directory**. These `.tla` files are only a reference: they are not compiled and they are not transpiler input.
