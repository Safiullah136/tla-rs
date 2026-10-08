# The smoltcp port: discipline, transformations, ledger

> The N line's port ledger (roadmap §7, N1–N2, N6), on branch `smoltcp`. The first cut's ledger, for
> a re-implementation that this port replaces, is `first-cut/port-audit.md`. Code:
> `src/ports/smoltcp/`. Tools: `scripts/port_seed_smoltcp.py` (seeding) and
> `scripts/port_diff_smoltcp.py` (measuring).

## 1. Discipline

The rules of the raft-rs and Timely ports apply:
- **Port, don't rewrite.** Structure, call graph and statement order stay as they are.
- **Only what the toolchain rejects changes.** A construct changes only when rustc or Verus rejects it,
  and then only by a registered transformation (§2).
- **Performance.** Every transformation is performance-equivalent or better, or it is recorded as a
  cost.
- **Gate by configuration**, not by editing code.
- **Every changed site carries a marker** `[port, T<n>]` or `[port, NT<n>]`.

Fidelity is shown by the ledger (§4), by smoltcp's own tests on a fork, by differential traces against
the original crate, and by benchmarks (§6, N6).

## 2. Transformation categories

| Id | What | Where it comes from | Performance |
|---|---|---|---|
| T3 | an equivalent rewrite of one construct | raft-rs | equal |
| T7 | a std function given a Verus specification (`assume_specification`), the code unchanged | raft-rs | equal |
| T8 | `fmt` impls kept outside `verus!` | raft-rs | equal |
| T9-import | import re-anchoring: smoltcp's `crate::` is `crate::ports::smoltcp` here; `managed`, `phy` and `config` go to `shims.rs` | raft-rs, Timely | none (compile time) |
| NT1 | a function-pointer type as an opaque, trusted type with a `call` method (Verus rejects function pointers) | this line (N1 spike) | equal |
| NT2 | the congestion controller's trait objects (`&mut dyn Controller`) as a `match` over `AnyController`; `inner_mut()` / `inner()` return the enum, which has inherent methods of the controller's names, so call sites are unchanged | this line (N1 spike) | equal or better (static dispatch) |
| NT3 | feature resolution: a `#[cfg(feature = "X")]` line for a feature of the pinned set is dropped | this line | none (compile time) |
| NT4 | not carried: test modules (they run on the fork, N6); the packet codec of `wire/tcp.rs` (NG-codec); the packet buffer `storage/mod.rs` re-exports | this line | — |

**The pinned feature set** (NT3): `medium-ip`, `proto-ipv4`, `proto-ipv6`, `socket-tcp`,
`socket-tcp-reno`, `socket-tcp-cubic`, `socket-tcp-pause-synack`, `alloc`. Every other feature is off,
because rustc evaluates feature cfgs against the tla-rs crate, where none is set. That includes
`std`, `async`, `log`, `defmt`, `verbose` and `segmentation-offload`.

## 3. What is ported and what is the port's own

| Port file | Origin | Kind |
|---|---|---|
| `socket/tcp.rs` | `src/socket/tcp.rs` | port (lines 1–2990; the test module, 7,044 lines, is not carried) |
| `socket/tcp/congestion.rs`, `congestion/{no_control,reno,cubic}.rs` | same paths | port (test modules not carried) |
| `storage/{mod,assembler,ring_buffer}.rs` | same paths | port (`mod.rs` without the packet buffer) |
| `time.rs`, `rand.rs` | same paths | port (`time.rs` test module not carried) |
| `wire/tcp.rs` | `src/wire/tcp.rs` lines 2–3, 7–84, 91–130, 823–896, 993–1030, 1097–1111, 1171–1193 | port: `SeqNumber`, `Control`, `Repr`, the timestamp types, `HEADER_LEN`, the `field` offsets and `Repr`'s length methods; the codec (`Packet`, `TcpOption`, `parse`, `emit`, `PrettyPrint`, 1,197 lines) is not carried |
| `mod.rs` | `src/lib.rs` (module tree), `src/macros.rs` (the logging macros without `log`/`defmt`) | own |
| `socket/mod.rs` | `PollAt` verbatim from `src/socket/mod.rs:36-46`; `Context` stands for `iface::InterfaceInner` with the six methods the socket calls, same signatures | own |
| `wire/mod.rs` | `field` verbatim from `src/wire/mod.rs:73-76`; re-exports | own |
| `shims.rs` | `config` (one constant), `managed::ManagedSlice` 0.8, `phy::PacketMeta`, the IP layer's addresses, endpoints and `IpRepr` | own |

## 4. diff-1 ledger

### 4.1 Measured (N1, 2026-10-08)

`scripts/port_diff_smoltcp.py`. Comment and blank lines are included. "Carried" is the original
without what NT4 does not carry.

| File | Carried | Port | Removed | Verbatim |
|---|---|---|---|---|
| `socket/tcp.rs` | 2,990 | 2,971 | 41 | 98.6% |
| `socket/tcp/congestion.rs` | 106 | 96 | 11 | 89.6% |
| `socket/tcp/congestion/no_control.rs` | 11 | 11 | 0 | 100% |
| `socket/tcp/congestion/reno.rs` | 111 | 111 | 1 | 99.1% |
| `socket/tcp/congestion/cubic.rs` | 305 | 304 | 5 | 98.4% |
| `storage/mod.rs` | 31 | 29 | 2 | 93.5% |
| `storage/assembler.rs` | 339 | 339 | 1 | 99.7% |
| `storage/ring_buffer.rs` | 408 | 408 | 2 | 99.5% |
| `time.rs` | 351 | 351 | 0 | 100% |
| `rand.rs` | 40 | 40 | 0 | 100% |
| `wire/tcp.rs` | 270 | 270 | 2 | 99.3% |
| **Total** | **4,962** | | **65** | **98.7%** |

For comparison: raft-rs 98% at A1, Timely 97.8% at D1, libp2p-kad 98.1% at K1.

### 4.2 Every changed site

| Category | Sites |
|---|---|
| T9-import | `socket/tcp.rs` 10 (the `use` block, two `crate::wire::IPV{4,6}_HEADER_LEN` paths); one each in `congestion.rs`, `reno.rs`, `cubic.rs`, `assembler.rs` and `wire/tcp.rs`; two in `ring_buffer.rs` and in `wire/tcp.rs` (the `managed` import and `field`) |
| NT3 | `socket/tcp.rs` 15 (`socket-tcp-reno`, `socket-tcp-cubic`, `socket-tcp-pause-synack`, `proto-ipv4`, `proto-ipv6`); `congestion.rs` 10 |
| NT4 | test modules: `tcp.rs` 7,044 lines, `reno.rs` 349, `cubic.rs` 331, `assembler.rs` 366, `ring_buffer.rs` 394, `time.rs` 126; `wire/tcp.rs` codec, 1,197; `storage/mod.rs` two lines |
| T3, let chain | five sites: `tcp.rs` `RttEstimator::on_ack`, `Timer::set_keep_alive`, the ACK block of `process`, the delayed-ACK block of `process`; `cubic.rs` `absorb_idle`. Each `if a && let p = e { … }` became `if a { if let p = e { … } }`. None has an `else`, so the meaning is the same. The crate's edition (2021) rejects let chains |

## 5. N2: the expected rewrites

These are the N1 spike's findings (roadmap §7.1), to be applied as each module enters `verus!`:
- NT1 for `TcpTimestampGenerator`;
- NT2 for the congestion controller;
- trait default bodies moved;
- the closure in `Assembler::iter_contigs` as a loop;
- the `|`-plus-guard arm in `dispatch` split;
- T7 specifications for about 16 std functions;
- T8 for the `fmt` impls;
- Cubic's float code trusted (NG-cubic).

## 6. Fidelity and performance (N6)

Not started. Plan: roadmap §8.
