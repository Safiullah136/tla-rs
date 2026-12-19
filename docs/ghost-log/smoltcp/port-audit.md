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
| NT5 | visibility widened (`pub(super)` or private to `pub`), where a public open specification has to name the item | this line (N2) | none |
| NT6 | `Structural` added to a `derive` list, so that `==` is structural equality for Verus | this line (N2) | none (a marker trait) |
| NT7 | a long function split at its own top-level statement boundaries into private helpers, called in the original order. No statement changes. An early `return r` inside a helper becomes `return Err(r)`, and the caller returns `r`. Used where Verus's single-query body check does not converge (§5.12). Granted by the user on 2026-10-08 for `Socket::process` | this line (N2) | expected equal: private helpers in one crate, typically inlined; a `Result` tag per helper otherwise. Measured in N6 |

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

## 5. N2: into `verus!`

### 5.1 Method

Each module is wrapped in `verus!`. Formatting impls and the host's conversions stay outside: the
macro is closed around them and reopened, and the code is not moved (T8).

**Operators.** Verus does not allow `requires` on an implementation of an external trait method. The
operator impls of `Instant`, `Duration` and `SeqNumber` therefore get vstd's `*SpecImpl`
(`AddSpecImpl`, `SubAssignSpecImpl`, `PartialOrdSpecImpl`, and so on):
- `*_req` is exactly the condition under which the original neither overflows nor panics, so every
  `a + b` in the socket becomes an obligation at the call site;
- the spec is the original's arithmetic. For `SeqNumber` that is the wrapping of `wrapping_add` /
  `wrapping_sub`, through the spec function `wrap32`.

**Contracts.** These are added lines (`requires`, `ensures`, loop invariants, `proof` blocks). A
function that gets a named return value changes its signature line, `-> T {` becoming
`-> (r: T)`, and that line counts as changed in the measurement.

### 5.2 Ledger, part 1 (2026-10-08): `time`, `rand`, `wire/tcp`

95 items verified (with `shims::std_specs`), 0 errors, no auto-chosen triggers (Verus 0.2026.10.04).

| Module | Changes |
|---|---|
| `time.rs` | `verus!` with T8 closures around `Display`/`defmt` and the std/`core::time` conversions. NT5: `Instant::micros` and `Duration::micros` made `pub`, since a public open specification cannot name a private field. T3 ×3: `pub const ZERO/MAX: T = f(..)` as `pub exec const ZERO: T ensures … { f(..) }`, because Verus does not evaluate an exec `const fn` in a const initializer. Contracts on the constructors and accessors. The generic `from_micros`, `from_millis` and `from_secs` use `call_requires` / `call_ensures` of `T::into`, which vstd specifies for the integer types. The `i64` accessors' `ensures` hold for non-negative instants only: Rust's `/` and `%` truncate, the spec's are Euclidean. 18 operator `*SpecImpl`s. T7: `i64::unsigned_abs` |
| `rand.rs` | `verus!`. One `proof` line (`s >> 61 <= 7` by bit-vector) so that `29 - (s >> 61)` provably does not underflow. `rand_source_port` (unused by the socket) is allowed to loop without a decreases clause |
| `wire/tcp.rs` | `verus!`, T8 closures. **NT1**: `TcpTimestampGenerator` is a newtype `(pub fn() -> u32)` declared outside `verus!`, with an external type specification and a trusted `call`. `generator?()` becomes `generator?.call()`. This changes the public type of `Socket::set_tsval_generator`'s argument, which the fork has to wrap (N6). T3: the `sack_ranges` iterator chain in `Repr::header_len` as a `while` loop. Contracts: `header_len() <= 68`; `buffer_len` and `segment_len` require the payload length to leave room. Five `SeqNumber` `*SpecImpl`s, including serial order as the sign of the wrapped difference |

**Measured after part 1.** 98.0% verbatim over the carried lines. `time.rs` is at 93.4% and
`wire/tcp.rs` at 95.2%, and most of their changed lines are signatures that now name the return
value for an `ensures`.

### 5.3 Ledger, part 2 (2026-10-08): the shims and the ring buffer

151 items verified for all modules so far, 0 errors, no auto-chosen triggers.

| Module | Changes |
|---|---|
| `shims.rs` | Every shim inside `verus!`. **`managed::ManagedSlice`** has a view (the element sequence) and exact specifications of `Deref` and `DerefMut`: the slice `deref_mut` returns *is* the storage, and its final content is the storage's final content (Verus's `final(..)`). So writes through the slices the ring buffer hands out are tracked, and no `DerefMut` call site needs rewriting (raft-rs had to rewrite 73). The IP addresses are plain octet newtypes (equality and `is_unspecified` specified) instead of `core::net` types, whose equality vstd does not specify. Conversions carry `FromSpecImpl`. `std_specs`: `i64::unsigned_abs`, `cmp::min`, `cmp::max` (T7) |
| `storage/ring_buffer.rs` | `verus!`. Closed `wf` (length ≤ capacity, `read_at` inside the storage, capacity ≤ `isize::MAX`), `spec_len`, `spec_capacity`, `spec_idx`; contracts on every method the socket calls. The closure-taking `enqueue_many_with` / `dequeue_many_with` require that `f` returns at most the slice's length (the original's `assert!`), which is the application's contract for `send` / `recv` (an NG row in N3). **T3**: `dequeue_slice`'s two closures write into a captured `&mut data`, which Verus rejects; they are inlined into one helper, `dequeue_into`, called twice. Closure `ensures` added to `enqueue_slice`'s closures. `#[verifier::external]` for what the socket does not reach: `reset` (needs `T: Resettable`), the one-element `enqueue_one(_with)` / `dequeue_one(_with)`, `enqueue_many` / `dequeue_many`, and `From<ManagedSlice>`, which cannot state the capacity bound because it is a trait impl |

**An obligation surfaced.** `get_unallocated` computes `self.length + offset` before it checks
`offset` against the window. Its contract therefore requires `len + offset <= isize::MAX`, which the
socket's caller (`process`, through `write_unallocated`) has to establish from its own window check.

### 5.4 Ledger, part 3 (2026-10-08): the whole port inside `verus!`

223 items verified, 0 errors, no auto-chosen triggers. `[N2 R1]` bodies, trusted until removed:
- `socket/tcp.rs`: 99, i.e. every function;
- `storage/assembler.rs`: 8 (`new`, `clear`, `is_empty`, `add_then_remove_front`, and the
  internal `add`, `remove_front`, `remove_contig_at`, `add_contig_at`).

| Module | Changes |
|---|---|
| `storage/mod.rs` | `verus!` |
| `storage/assembler.rs` | `verus!`, T8 closures. Abstraction: `spec_start`, `spec_has` (the offsets holding data), `spec_extent`, `wf` (smoltcp's documented invariant plus an extent bound). Contracts for what the socket calls; `add_then_remove_front`'s contract is the one the socket's proof relies on (what is added, what contiguous prefix is removed, how the rest shifts). `Contig`'s helpers verified with contracts. `iter_data` is `external` (it returns an iterator); its two callers in `ack_reply` (the SACK option) are N2 work |
| `socket/mod.rs` | `verus!`. `Context`'s accessors specified; `has_ip_addr` and `get_source_address` trusted (iterator adaptors over the host's address list) |
| `socket/tcp/congestion.rs` | `verus!`. **NT5**: `Controller` widened from `pub(super)` to `pub`, which avoids a Verus internal error with default bodies. The trait gains `spec fn inv` and contracts. **NT2**: `inner_mut` / `inner` return the enum itself; `AnyController` has an inherent method for each controller method, dispatching by `match`, so the ten call sites in `tcp.rs` are unchanged. `AnyController::inv` is closed |
| `congestion/reno.rs` | `verus!`, **verified**. The invariant `1 <= mss <= u16::MAX`, `cwnd >= 1`, `ssthresh >= 1` makes the congestion-avoidance division `mss * mss / cwnd` defined. `set_mss` requires a positive MSS, which the socket ensures: it ignores an MSS option of 0 and raises the rest to `MIN_REMOTE_MSS` |
| `congestion/cubic.rs` | `verus!`; every body `external_body` (NG-cubic); the `f64` constants outside `verus!` |
| `congestion/no_control.rs` | `verus!`, verified |
| `socket/tcp.rs` | `verus!`, 11 T8 closures around `Display` / `Error` / `fmt::Write` impls. T3: `ACK_DELAY_DEFAULT` and `CLOSE_DELAY` as `exec const`s. Every function `[N2 R1]` |

### 5.5 Ledger, part 4 (2026-10-08): `RttEstimator`, `Timer`

`tcp.rs` with `time` and the std specifications: 118 items verified, 0 errors.
- **Bounds.** The exec obligations rest on spec bounds stated next to the RTO constants:
  - `now_ok`: the host's clock is in [0, 2^62] µs (NG-clock);
  - `duration_ok`: a configured duration is at most 2^60 µs (NG-config);
  - `instant_ok`: every stored instant is in range;
  - one axiom, `axiom_rtt_sample_bounded` (failure-log.md #1).
- **`RttEstimator`** (closed `inv`: `srtt` and `rttvar` at most 2^29 − 1, RTOs at most 60 s,
  `rto_count < 3`, a sampled timestamp in range) is verified: `default`, `reset`,
  `retransmission_timeout`, `smoothed_rtt`, `sample`, `on_send`, `on_ack`, `on_rto`,
  `on_retransmit`, and `rto_millis`. T3: in `on_ack` the sample is bound to a `let` so the axiom can
  name it.
- **`Timer`** (`inv`: its instants in range, a probe delay at most 60 s) is verified: all 17
  functions. The two `interval.map(|interval| timestamp + interval)` closures get a contract
  (`requires`/`ensures`, added lines).
- **T7.** `i32::unsigned_abs`, `u32::div_ceil`. `Duration`'s derived `Ord` gets an `OrdSpecImpl`
  ordering by `micros`. Verus does not check a spec impl against a derived impl, so this one is
  trusted. It is the obvious one for a one-field struct. [2026-10-29] Verus 0.2026.10.18's `Ord::min` /
  `Ord::max` specify the result only when the `PartialOrd` spec is given too and agrees, so `Duration`
  also gets a `PartialOrdSpecImpl`, the same order.

### 5.6 Ledger, part 5 (2026-10-08): the socket's invariant, constructor, setters, accessors

`tcp.rs` with the congestion modules: 104 items verified, 0 errors.

**The invariant.** `Socket::wf` (closed) conjoins:
- the buffers' `wf` and their 1 GiB bound;
- the assembler's `wf`;
- the RTT estimator's, timer's and congestion controller's invariants;
- `remote_win_shift <= 15`;
- the configured durations' bound and every stored instant in range;
- `MIN_REMOTE_MSS <= remote_mss <= u16::MAX`;
- a hop limit that is not `Some(0)`.

`spec_state` exposes the state.

**Verified.** `new`, `reset`, and the setters and accessors: `set_tsval_generator`,
`timestamp_enabled`, `set_congestion_control`, `congestion_control`, `timeout`, `ack_delay`,
`min_rto`, `initial_rto`, `nagle_enabled`, `pause_synack`, `set_timeout`, `set_ack_delay`,
`set_min_rto`, `set_initial_rto`, `set_nagle_enabled`, `keep_alive`, `set_keep_alive`,
`hop_limit`, `set_hop_limit`, `listen_endpoint`, `local_endpoint`, `remote_endpoint`, `state`.

**Application contracts** (NG-config):
- both buffers at most 1 GiB (the original panics on a larger receive buffer; failure-log #3 for the
  transmit buffer);
- configured durations at most 2^60 µs (#2);
- no hop limit of 0 (the original panics).

**Edits.**
- One `proof` line in `new`: `1 << 30 == 2^30` by bit-vector.
- NT5: `AnyController` widened from `pub(super)` to `pub`, so that its invariant is an open
  specification the socket can use.
- T7: `usize::leading_zeros`, a partial and true specification.

### 5.7 Ledger, part 6 (2026-10-08): predicates, queues, close/abort, replies; NT6

All port modules: 297 items verified, 0 errors, no auto-chosen triggers (`vall.sh`).

**Verified.**
- Predicates: `is_listening`, `is_open`, `is_active`, `may_send`, `may_recv`, `can_send`,
  `can_recv`.
- Queues: `recv_capacity`, `send_capacity`, `send_queue`, `recv_queue`, `flight_size`,
  `cwnd_remaining`.
- `set_state`, `close`, `abort`, `random_seq_no`, `reply`, `rst_reply`.

**Changes.**
- **The invariant gains** that SND.NXT is not behind SND.UNA:
  `wrap32(remote_last_seq − local_seq_no) >= 0`, which `flight_size`'s subtraction needs. `process`
  and `dispatch` are still `[N2 R1]`, so their preservation of it is checked when they are.
- **NG-codec** as `repr_ok`: the codec clamps a received window scale to 14, and a payload fits a
  datagram (≤ 65535). `rst_reply` requires it, and also that the segment is not an RST (the
  original `debug_assert!`s it).
- **NT6.** `Structural` is added to 29 `derive` lists of types the code compares with `==` (`State`,
  `Control`, `Timer`, `AckDelayTimer`, `Tuple`, `SeqNumber`, `Instant`, `Duration`, the IP shims, …).
  Without it Verus does not read a derived `PartialEq` as structural equality. It adds no code at run
  time.
- **T3.** `SeqNumber`'s `#[derive(Default)]` is written out as `impl Default` with the same value,
  because vstd has no specification of a derived `Default`.

### 5.8 Ledger, part 7 (2026-10-08): listen, connect, the transmit predicates

All port modules: 308 items verified, 0 errors.

**Verified.**
- `listen`, `connect`, `timed_out`, `seq_to_transmit`;
- `delayed_ack_expired`, `ack_to_transmit`, `immediate_ack_to_transmit`, `window_to_update`;
- `scaled_window`, `last_scaled_window`.

**The invariant gains the receive-window relation.** RCV.NXT (`remote_seq_no + rx_len`) has not
passed the right edge of the window last advertised (`remote_last_ack + (remote_last_win << shift)`),
so `last_scaled_window`'s `last_ack + last_win - next_ack` is defined. Because smoltcp accepts only
in-window text, `process` (still `[N2 R1]`) must preserve it.

**NG-host as `ctx_ok`.** The interface's clock is in range, and its IP MTU and MTU are in [68, 65535].
Below 60, `seq_to_transmit`'s `ip_mtu - ip_header_len - TCP_HEADER_LEN` underflows. 68 is IPv4's
minimum MTU.

**Proof and specification additions.**
- A bit-vector line: a `u16` window shifted by at most 15 stays below `i32::MAX`, so
  `last_ack + last_win` is defined even at the 1 GiB / shift-15 corner of failure-log #4.
- `RingBuffer::len` exports `len <= capacity <= isize::MAX` (its `wf` is closed).
- `Context::rand` states that it changes only the generator.
- `random_seq_no` keeps `ctx_ok`.
- T7: `Result::unwrap_or`.

### 5.9 Ledger, part 8 (2026-10-08): send and receive

All port modules: 319 items verified, 0 errors.

**Verified.** `send_impl`, `send`, `send_slice`, `recv_error_check`, `recv_impl`, `recv`,
`recv_slice`, `peek`, `peek_slice`.

**Contracts.**
- **NG-app.** The application's closures for `send` / `recv` return at most the slice's length;
  the original asserts this in `enqueue_many_with` / `dequeue_many_with`.
- **Closure contracts** (added lines) on the internal closures `send` and `recv` pass to
  `send_impl` / `recv_impl`.
- **The receive-window relation survives a read:** `remote_seq_no += size` moves `size` octets from
  the buffer's length into its start, by `lemma_wrap32_shift`.
- `RingBuffer::lemma_len_bound` exports `len <= capacity <= isize::MAX`.

**Changes.**
- **T3.** `recv_slice` passes `recv_impl` a closure that dequeues into a captured `&mut data`, which
  Verus rejects. `recv_impl`'s body is inlined with that closure: `recv_error_check`,
  `dequeue_slice`, `remote_seq_no += size`. The original's `cfg(verbose)` trace is compiled out.
- These functions use Verus's new mutable-reference style (`final(..)`).

### 5.10 Ledger, part 9 (2026-10-08): ack_reply, challenge_ack_reply, accepts, poll_at

All port modules: 327 items verified, 0 errors. `tcp.rs` has two `[N2 R1]` bodies left, `process` and
`dispatch`; three more marks are on code compiled out (the `async` wakers and the `cfg(test)`
`random_seq_no`).

**`ack_reply`.**
- It sets `remote_last_ack` to RCV.NXT and `remote_last_win` to the window it advertises. The
  receive-window relation then holds again, by `lemma_wrap32_add_sub` and the 15-bit-shift bound.
- **T3**: the two SACK iterator chains (`iter_data().map(..).find(..).map(..)` and
  `iter_data().map(..).next().map(..)`) are `while` loops over the contigs. A port-added assembler
  accessor, `Assembler::data_range(i)`, returns what `iter_data` yields for contig `i`. Its body is
  `[N2 R1]` until the assembler step. Its contract, `left < right <= spec_extent`, together with
  the new invariant conjunct `assembler.spec_extent() <= 2^30`, makes `ack + left` / `ack + right`
  defined.

**The rest.**
- **`poll_at`, T3**: `*[a, b, c].iter().min().unwrap_or(&PollAt::Ingress)` becomes
  `a.min(b).min(c)` (the same value for a non-empty array).
- `challenge_ack_reply` and `accepts` are verified as they are.
- `scaled_window` requires only what it reads, because `ack_reply` calls it while the invariant is
  being restored.

### 5.10a Ledger, part 10 (2026-10-08): `process`'s contract and proof; the invariant split

This part's edits are contracts, proof blocks and spec functions only; no code line changes. The
body check of `process` did not converge, and §5.12 records how that was resolved (NT7).

**`process`'s contract.**
- It requires `wf`, `ctx_ok`, `repr_ok` and `spec_accepts`. `spec_accepts` is a spec mirror of
  `accepts`; `accepts` now ensures it, because the original `debug_assert!`s it.
- It also requires two premises from the failure log:
  - `ng_syn_window` (#5–#7): a SYN in LISTEN or SYN-SENT must leave the receive-window relation
    intact.
  - `ng_fin_edge` (#8): after a FIN taken past the right edge, the segment must not sit 2^31 away.
- It ensures `wf` and `ctx_ok`.

**The invariant split.** `wf` is now three parts:
- `wf_core` holds the bounds, with a new conjunct: the assembler's extent is at most the buffer's free
  space.
- `rwin_ok` is the receive-window relation, now bounded on both sides:
  `0 <= rel <= free space`, or `rel == -1` after a FIN (#8).
- A new FIN clause: `rx_fin_received ==> post_fin(state)`.

`ack_reply`, `ack_to_transmit`, `immediate_ack_to_transmit` and `flight_size` require only
`wf_core`, because `process` calls them while the relation is broken. `ack_reply` re-establishes it.
`set_state` requires nothing, and ensures field-by-field that only `state` changes, that `wf_core` is
kept, and that `rwin_ok` is unchanged. `last_scaled_window` requires a state before a FIN.

**Supporting contracts.**
- `RingBuffer::get_unallocated` and `write_unallocated` state that a write which fits the window is
  written in full.
- `scaled_window` states that the advertised window, scaled back, fits the free space.
- `SeqNumber::max` and `min` state their results.
- `reset` states `!rx_fin_received` and `remote_last_ack == None`.

**Sequence-number lemmas.** In `process` the sequence arithmetic goes through lemmas, with
`wrap32` hidden:
- `lemma_overlap` and `lemma_overlap_neg`, over the acceptability test `in_window`;
- `lemma_ack_len`;
- `lemma_rcv_advance` and `lemma_fin_rel`.

**Assembler.** `is_empty`, `new` and `clear` used to state a quantifier over `spec_has`, and so did
`add_then_remove_front`. These quantifiers are now named, closed predicates (`spec_no_data`,
`spec_added`), so that callers needing only the extent do not see them.

## 5.12 N2: `process`, split (NT7); verified

`process` is 700 lines over a 33-field struct. Verus checks a function body as one query, and every
branch merge makes the socket an if-then-else over the branches' states.

**What did not work.**
- With the predicates transparent, no rlimit up to 600 converged.
- Hiding `wrap32` and the invariant made it cheaper, and so did checkpoints after the merges. Cuts up
  to the receive write then verified, but the whole body still exceeded rlimit 100. Near the limit,
  the result was not monotone in the cut point.

**The split.** With the user's approval (2026-10-08), `process` is split by NT7 at its own top-level
statement boundaries into five private helpers:
- `process_check_ack`: the ACK check;
- `process_check_window`: the acceptability test and the text taken;
- `process_update_state`: the acknowledged octets and the state transition;
- `process_update_remote`: the peer's window, the dup-ACK and new-ACK handling, the timers;
- `process_payload`: the reassembler, the receive buffer, the delayed ACK.

The statements are the original ones, in the original order. Eighteen early `return`s become
`return Err(..)`. `process` is five calls.

**The contracts between the pieces carry only what the next piece reads:**
- the ACK bound `spec_ack_ok`;
- the window: taken text fits `rcv_wnd`, the window relation measured from RCV.NXT;
- that the window is unchanged by the state transition, or one smaller after a FIN, which is then
  recorded;
- the receive-side fields each piece leaves alone.

The lemmas are those of §5.10a. One more contract was needed: `Control::quash_psh` states its
result. The interface lemmas from the earlier attempt (`lemma_wf_facts`, `lemma_core_intro`,
`lemma_wf_intro`) are removed.

**Result:** all port modules, 344 items verified, 0 errors.
- `process_update_remote` carries `rlimit(30)`.
- Everything else uses the default rlimit.
- `tcp.rs` is 94.5% verbatim and the port as a whole 94.0%.
- The `[N2 R1]` marks left in `tcp.rs` are `dispatch` and three compiled-out bodies (the `async`
  wakers and the `cfg(test)` `random_seq_no`).

## 5.13 Ledger, part 12 (2026-10-08): two more invariant bounds; `dispatch` (NT7, T3)

All port modules: 349 items verified, 0 errors.
- `tcp.rs` has no `[N2 R1]` body left except the three compiled-out ones.
- The assembler bodies are next.
- `tcp.rs` uses `rlimit(30)` once (`process_update_remote`); everything else runs at the default.

**Two bounds added to `wf_core` for `dispatch`.**
- **The flight is bounded:** `0 <= SND.NXT - SND.UNA <= tx_len + 2`, meaning queued text plus at most
  a SYN and a FIN. Without it, `dispatch`'s `remote_last_seq.max(seq + segment_len)` could wrap past
  SND.UNA.
  - `send_impl`'s closure now has to leave the buffer no shorter.
  - `process_update_state` hands `process_update_remote` the ACK's distance from SND.UNA, which is at
    least `ack_len`.
  - `lemma_sub_chain` shows that the flight shrinks by that distance.
  - `flight_size` requires only `SND.NXT - SND.UNA >= 0`, because `process_update_remote` calls it
    between the dequeue and the SND.UNA update.
- **The peer's window is bounded:** `remote_win_len <= 65535 << 14`, so `local_seq_no +
  remote_win_len` is defined. A `bit_vector` step proves it where the window is scaled.

**Supporting contracts.**
- `Repr::header_len` states `20 <= r`.
- `RingBuffer::get_allocated` states that it returns nothing past the queue.
- `lemma_ack_len` also gives the ACK's distance from SND.UNA.

**`dispatch`.**
- **T3**: the arm `State::Established | State::CloseWait if ..` (an or-pattern with a guard, which
  Verus rejects) is two arms with the same guard and body. The N1 spike predicted this.
- **NT7**: as one body check it exceeded the rlimit, so it is split, like `process`, into two private
  helpers:
  - `dispatch_decide`: the timers and the send decision. Its five `return Ok(())` become
    `return Err(Ok(()))`.
  - `dispatch_send`: building the segment, `emit`, and the updates.

  Building and sending stay in one piece, because the segment borrows the transmit buffer up to the
  last statement. Both helpers verify at the default rlimit.
- **Contract.**
  - `wf`, `ctx_ok`, and the NG-host premise on `emit`: it takes any packet and keeps `ctx_ok`.
  - `ng_synack_window` (failure-log #5, passive side). Without it, `dispatch_send`'s `wf`
    postcondition fails; checked by removing it.

## 5.14 Ledger, part 13 (2026-10-09): the assembler

All port modules: 381 items verified, 0 errors, and no auto-chosen trigger in the smoltcp port.
- No `[N2 R1]` body is left that the build compiles. The three marks in `tcp.rs` sit on code compiled
  out: the two `async` waker registrations and the `cfg(test)` `random_seq_no`.
- Two functions carry an rlimit: `Assembler::add` at 100 and `Socket::process_update_remote` at 30.

**The abstraction.**
- `spec_has(k)` is now a finite disjunction over the four contigs (`has_upto`), so proofs unfold it
  instead of searching for a witness.
- `spec_added` (data added, then the front `n` offsets removed) is stated for offsets `>= 0`. As first
  written it claimed the shift for negative offsets as well, which is false once front data moves
  out. This was a contract error, not a code error.
- `spec_lo`, `spec_hi` and `spec_front_data` are added, and `lemma_start_mono` shows that offsets only
  grow along the contigs.

**Bodies.**
- `new`, `clear`, `is_empty`, `remove_contig_at`, `remove_front` and `data_range` (part 14,
  8fdf7c52).
- `add_contig_at`: it returns `&mut Contig` in the new mutable-reference style.
- `add`: three paths, each closed by a lemma.
  - `lemma_append`: the range lands after the last data.
  - `lemma_insert`: the range lies strictly inside a hole.
  - `lemma_merge`: the range touches data and absorbs the contigs it reaches.

  `lemma_merge` is proved per `(i, m)`: ten lemmas with constant indices, because the generic body
  does not converge. `lemma_merge_from_steps` assembles its precondition from what the three steps
  of `add` leave (coalesce, shift, extend), so that `add`'s own query stays small. The find loop has
  `loop_isolation(false)`, because its early returns read the entry `offset` that `ensures` refers
  to.
- `add_then_remove_front` composes `add` with `remove_front`. Its offset-0 shortcut is
  `lemma_front_hole`.

No assembler obligation failed on the code: nothing is added to the failure log.

**Transformations.**
- **T3, `add_contig_at`**: `for i in (at + 1..len).rev()` is a descending `while` over the same
  indices, because Verus's for-loop over a reversed range exposes no position.
- **T3, `new`**: the local `const EMPTY: Contig = Contig::empty()` is an `exec const`, as in
  `time.rs`.
- **T3, `add_then_remove_front`**: `Ok(self.remove_front())` names the call (`let r = ..; Ok(r)`), so
  that the proof can relate the two states.
- **T7**:
  - `Option<&T>::copied`, used by `add`'s shift (vstd's own since Verus 0.2026.10.18; the port's copy
    was removed at the merge of `main`, 2026-10-29).
  - `[T]::fill`, used by `clear`. Its elements are `cloned` from the value, which for the `Copy`
    `Contig` is the value.

## 5.15 Ledger, N3-1 (2026-10-09): ring buffer contents

This part is contracts and proofs (`coupling.md` §7.1), plus one transformation:
- **T3, `enqueue_slice`.** The two closures passed to `enqueue_many_with` become two calls of a new
  private helper, `enqueue_into`. Its body is `enqueue_many_with`'s with the closure's inlined, in the
  same order (the `read_at` reset, `write_at`, the contiguous window, the copy, `assert!`, the length).
  This is the `dequeue_slice` / `dequeue_into` pattern from N2.

The result: 384 items verified, 0 errors.

## 5.16 Ledger, N3-4 part 1 (2026-10-09): `Assembler::add` split (NT7); the first application calls

**`Assembler::add` (NT7).** N2 verified `add` at `rlimit(100)`. In N3, adding one unrelated lemma to
the module pushed it over that limit: the proof sat on the edge. Hiding the coverage definitions did
not help. So `add` is split at its own top-level statement boundaries, by the same rule as `process`
and `dispatch`:
- `add_find`: the loop that finds the contig the range starts in, with the append past all data. It
  verifies at the default rlimit.
- `add_at`: the insertion into a hole, or the merge. It passes at 60 and carries `rlimit(100)` for
  margin.

The statements are the original ones. The two early returns inside the loop become `return Err(..)`.
`add` itself is three statements and verifies at the default.

**Application calls.** `abort`, `close`, `listen` and `connect` keep `coupled()` and close their
spec actions (`coupling.md` §1.2):
- leaving TIME-WAIT for a new open is `Abort` first;
- `close` in LISTEN or SYN-SENT is `Abort`.

They use two ghost-only helpers, `log_step` and `log_steps`, which compile to nothing.
`Socket::is_open` gains a contract.

The result: 426 items verified (port and TCP spec), 0 errors.

## 5.17 Ledger, N3-5 (2026-10-09): `dispatch`

**T3: one change.** In `dispatch_send`, the keep-alive payload `b"\x00"` becomes `&[0u8]`. It is
the same single zero octet with the same `'static` lifetime. Verus gives a byte-string literal no
view, so without the rewrite nothing can be said about what the keep-alive carries.

**Contracts only** (ensures added, bodies unchanged):
- `TcpRepr::is_empty`;
- `Timer::should_keep_alive`, `Timer::should_retransmit` and `Timer::should_zero_window_probe`;
- `Timer::set_for_idle` (now ensures `Idle`, which implies the old ensures).

**Ghost only.**
- A free function `log_push(&mut SocketGhost, ..)`. `dispatch_send` cannot call `&mut self` methods
  while the segment borrows the transmit buffer.
- Ghost snapshots and the spec views `out_seg`, `emit_rec` and `built`.
- `hide(coupled)` and `hide(wrap32)` in `dispatch_send`, with one `reveal(wrap32)` before its last
  `wf`.

**rlimit.** `dispatch_send` carries `rlimit(120)` and passes at 60. `dispatch_decide` keeps
`rlimit(60)`. No new NT7 split: the borrow above rules out separating the construction from `emit`,
and splitting after `emit` would change what the helpers receive.

## 5.18 Ledger, N3-6 (2026-10-09): `process`

**One glue change, in NT7 glue.** `process`'s last statement `self.process_payload(..)` (the call is
NT7 glue, not smoltcp's) becomes `let r = self.process_payload(..); .. r`. The result is named, so
that the ghost log can record the reply. No smoltcp statement changed.

**Contracts only** (ensures added, bodies unchanged):
- `Socket::reply`, `rst_reply`, `ack_reply`, `challenge_ack_reply`: the reply's shape, and what each
  changes.
- The five `process_*` helpers: exactly what each changes (`drop_frame`, `reset_frame`, `us_post`,
  `ur_post`, `pl_post`); the slice `process_check_window` takes; `process_check_ack`'s ACK facts.
- `Timer::is_idle` and `Timer::is_zero_window_probe`.
- The reassembler: `add_find`, `add_at`, `add`, `remove_front`, `add_then_remove_front`, as listed
  in `coupling.md` §7.5. `spec_added` is now `open`.

**New preconditions.**
- `process_check_window`: the state is not CLOSED, which `accepts` already guarantees.
- `process_update_remote`: a TIME-WAIT timer comes with everything acknowledged, which
  `lemma_us_timer` proves.

**Ghost only.** The ghost ISNs are assigned in `process_update_state`'s two SYN arms. The
ghost-only helpers `log_early` and `log_main` compile to nothing.

**rlimit.** `process` carries `rlimit(60)` and passes at 30. No helper's limit changed.

## 5.19 Ledger, N10 (2026-10-29): the shared library, IOMatch in the contracts

**Glue changes** (none in a smoltcp statement):
- `dispatch` (NT7 glue): `self.dispatch_send(cx, emit, tuple)` becomes `let r = self.dispatch_send(..); .. r`,
  and the `Err(r) => return r` arm becomes a block with a ghost proof before the same `return r`. The
  result is named so that the proof can follow the call (T3, as `add_then_remove_front` in §5.14).
- `Context` (the port's stand-in for the interface, `socket/mod.rs`): a ghost field `wire: Ghost<Seq<WireSeg>>`
  (compiles to nothing; `Context::new` sets it empty). `Ghost` has no `Debug`, so the `#[derive(Debug)]`
  is written out by hand outside `verus!`, printing the same fields as before. The fork maps `Context` to
  smoltcp's own `iface::Context`; the field is never named in exec code.

**Named results** (Verus syntax, no code change): `process` and `send_slice` name their return values for
their contracts.

**Contracts only.** `process`, `dispatch` (and `dispatch_decide`, `dispatch_send`), `listen`, `connect`,
`close`, `abort`, `send_slice`, `recv_slice` and the ten setters state the records they add (`coupling.md`
§9). `dispatch`'s `emit` gains a precondition: the interface records the packet it sends on the context's
wire, and only it (NG-host). `Context::rand` and `random_seq_no` keep the wire.

**Shims (Verus 0.2026.10.18, N9).** `Option::copied` is vstd's; `cmp::min` / `cmp::max` are the
crate-wide specifications of `ports/openraft/shims/verus_glue.rs`; `Duration` gains a `PartialOrdSpecImpl`
(§5.4's T7 note).

**Solver.** `lemma_data_sync` carries `#[verifier::spinoff_prover]`: the shared context grew with the wire
record and the function tipped over the default rlimit; no rlimit changed.

## 5.20 Ledger, A18-2b (2026-10-30): the emission recorded before it leaves

`dispatch_send` appended the emission's segment after `emit` returned `Ok`, so a socket that crashed between
the two had a segment on the wire with no record of it, and the run theorem's network contract (C2) failed at
that point. The segment is now appended before `emit` is called, and taken back if `emit` fails:

| Site | Change | Category |
|---|---|---|
| `dispatch_send`, `emit(cx, packet_meta, (ip_repr, repr))?` | spelled out as `match emit(..) { Ok(()) => {}, Err(e) => { <ghost>; return Err(e); } }`; `?` on a `Result<(), E>` in a function returning `Result<(), E>` converts `E` to itself, so the two are the same | T3 |
| `dispatch_send`, the `log_push` of the `Emit` record | moved before `emit`; the `Err` arm restores the ghost log (`self.gh.log = Ghost(lb)`) | ghost only |

At every point of a run the log now holds the record of every segment the socket has put on the wire. A
record whose packet never left (the `Err` arm before its restore, or a crash between the append and `emit`)
reads as a lost packet, which the network model allows. The socket module verifies unchanged: 221 items, 0
errors.

## 5.21 Ledger, contract audit (2026-10-31): one contract eliminated

Proof-only changes; the code is unchanged. `coupling.md` §11 has the audit they come from.

| Site | Change | Category |
|---|---|---|
| `RingBuffer::read_allocated` | `requires offset + data.len() <= isize::MAX` → `requires offset <= isize::MAX`: the octets it reads lie within the buffer, so `offset + read` stays below the buffer's own bound | ghost only (contract) |
| `Socket::peek_slice` | `requires data.len() <= isize::MAX` deleted (no caller obligation is left) | ghost only (contract) |

Verification after the change: `ring_buffer` and `socket::tcp` verify on Verus 0.2026.10.18, 0 errors, 0
trigger notes.

**Tried and set aside: the clock's lower bound.** `now_ok` and `instant_ok` with a lower bound of
`now_min()` = −2^60 µs instead of 0, and the spec time of a reading `tv(t)` = `t.micros − now_min()` (a
`closed spec fn`) at the record times and in the clock premise. `process_update_remote` and
`process_payload` then needed `spinoff_prover`; `dispatch_send` exceeded its rlimit of 120 with the time
passed in as a `Ghost<nat>` and with `spinoff_prover`. Its profile shows the cost in its fuel axiom and the
`From`/`Into` trait bounds, not in the clock terms, and two experiments of unrelated, equally small edits
also tipped it over: the function sits at the solver's limit. The change is reverted; the bound stays
(`coupling.md` §11, held with `std`).

## 5.22 Ledger, A24 (2026-11-21): the send wrapper takes its record

The socket's I/O records (`SocketGhost::sent`, `SocketGhost::recvd`, `coupling.md` §13) are extended where the
packet crosses. `emit_recorded`, the port's one call of the interface's `emit` (`[port, SR]`), crosses the send
record when `emit` returns `Ok`. It cannot take `&mut self` for that: the packet's payload borrows the transmit
buffer across the call. So the record is passed to it as a tracked argument, a borrow of a field disjoint from
the buffer.

| Site | Change | Category |
|---|---|---|
| `emit_recorded`'s signature | `fn emit_recorded(&self, emit, cx, meta, pkt, Ghost(lb), Ghost(r))` → `fn emit_recorded(Tracked(sent), emit, cx, meta, pkt, Ghost(s), Ghost(lb), Ghost(r))`: an associated function; the receiver, which the body never read, goes; `s` is the socket's ghost view for the premise. The exec arguments are the same | port scaffolding (the function is the port's) |
| `emit_recorded`'s body | `emit(cx, meta, pkt)` → `let x = emit(cx, meta, pkt); <ghost>; x`: the result named, so that the record crosses after the call | T3-like (a name for a value) |
| `dispatch_send`, the call | `self.emit_recorded(..)` → `Self::emit_recorded(Tracked(self.gh.sent.borrow_mut()), .., Ghost(s_x), ..)` | port scaffolding |
| `Context::wire` | the ghost field, its initializer in `Context::new` and the clauses about it are gone (the record moved to the socket) | ghost only |

No statement of upstream smoltcp changed. The compiled code differs by the receiver of a private function.

## 5.11 N2: the expected rewrites still to apply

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

Plan: roadmap §8. Performance (§6.1) and fidelity (§6.2) are done (2026-10-09). Not done: the Cortex-M
code size, and the `server`/`client` examples, which need a tap device.

### 6.1 Performance

Redone on 2026-11-02 with the current port and every fix, on a dedicated machine with 10 repetitions and
intervals, through the whole stack and against Linux over TAP: [perf.md](perf.md). It reaches the same
conclusions as below.

**Setup** (`scripts/bench/smoltcp/perf/`, `run.sh`). One body (`bench_common.rs`) is compiled three
times:
- **original**: an unmodified copy of `third_party/smoltcp` at the pin, with one benchmark module
  appended to `src/socket/tcp.rs` and one example calling it; cargo release, with the port's feature
  set (`std alloc medium-ip proto-ipv4 proto-ipv6 socket-tcp socket-tcp-reno socket-tcp-cubic
  socket-tcp-pause-synack`).
- **original+NT2**: the same, with only the port's NT2 change to `congestion.rs` applied
  (`patch_nt2.py`): the congestion controller dispatched by `match` instead of `&mut dyn Controller`.
- **port**: `src/ports/smoltcp` through `verus --compile --no-verify -C opt-level=3`, which erases the
  ghost code.

The body drives two sockets through `accepts`, `process` and `dispatch`, copying each emitted segment
to the other socket, so what is timed is the TCP socket and its buffers, with no interface or device.
The clock stays fixed: the original's `InterfaceInner` exposes no setter outside its test build, and
no timer fires in these workloads. Congestion control is Cubic on both sides (smoltcp's default when
the feature is on). The binaries run pinned to one core of an AMD EPYC 7702P; every figure is the
median of 5 runs.

**Results** (one representative run):

| Workload | Metric | original | original+NT2 | port |
|---|---|---|---|---|
| — | `size_of::<Socket>()` | 552 B | 552 B | 552 B |
| bulk, MTU 1500 (256 MiB) | throughput | 504 MB/s | 505 MB/s | 510 MB/s |
| | `process` per segment | 171 ns | 170 ns | 159 ns |
| | `dispatch` per segment | 250 ns | 241 ns | 233 ns |
| bulk, MTU 9000 | throughput | 590 MB/s | 590 MB/s | 589 MB/s |
| | `process` per segment | 288 ns | 294 ns | 302 ns |
| | `dispatch` per segment | 401 ns | 400 ns | 390 ns |
| request/response, 64 octets | per round trip | 1746 ns | 1743 ns | 1590 ns |

Both sides emit the same number of segments (188,254 and 35,589) and read the same stream (the
checksums agree), so on these workloads the port behaves identically.

**Variation.**
- Repeated runs of one binary vary by under 1% (3% for one metric).
- Rebuilding moves the per-call figures by up to about 5% (code layout). One earlier build of
  original+NT2 measured `dispatch` 243 ns and the round trip 1656 ns.
- Building both sides with `codegen-units=1` leaves the picture unchanged.

**Attribution.**
- **Throughput is equal within 2%.**
- **The port is up to about 10% faster per call** in `dispatch` at MTU 1500 and in the round trip.
  Most of this is NT2: original+NT2 recovers part or all of the gap, depending on the build.
  smoltcp's `AnyController::inner_mut()` returns `&mut dyn Controller`, so every congestion-control
  call (several per segment) is an indirect call. The port dispatches by `match`.
- **`process` at MTU 9000 is 3–8% slower in the port**, across builds. Callgrind on the 9000-octet
  workload counts the same instructions on both sides: `process` inclusive 39.47 M (original+NT2)
  against 39.65 M (port), +0.5%; `write_unallocated` and `memcpy` identical; program totals within
  0.1%. The difference is therefore not extra work (no ghost residue, no transformation adding code);
  it is code layout. Recorded, not fixed.
- No transformation makes the port slower in instructions executed.

**Code size** (x86-64, the reached TCP socket, storage and congestion functions that were not
inlined): 13,147 bytes in 38 functions (original) against 12,459 bytes in 18 functions (port).
- `process`: 4,674 bytes against 4,737.
- `dispatch`: 3,811 bytes against 4,136. NT7's `dispatch_decide`/`dispatch_send` are inlined back.

The Cortex-M `no_std` build of roadmap §8 is not done: the toolchain on this host has only the
x86-64 target, and the port's build path is Verus's compiler.

### 6.2 Fidelity: the fork, smoltcp's tests, the examples, differential traces

**The fork** (`scripts/bench/smoltcp/fork/make_fork.sh`, `fork_layout.py`; build with `env.sh`, Verus's
rustc 1.98.1 and vstd at the verifier's commit `fc7d32e`). A copy of smoltcp at the pin in which:
- the port replaces `socket/tcp.rs`, the congestion controllers and `storage/{assembler,ring_buffer}.rs`;
- the port's environment shims are mapped back to smoltcp's own modules (`wire`, `time`, `rand`,
  `socket::Context`, `config`, `phy`, `managed`), so the interface, the examples and the TCP socket
  share one set of types;
- the spec is `crate::protocol::Tcp`, needed only for the ghost fields' types.

`verus!` erases the specifications and proofs in a plain build. The fork needs three mechanical
edits:
- imports of spec-only items move under `#[cfg(verus_only)]` (`fork_ghost_imports.py`, from Timely);
- two loop attributes that only steer the proof are dropped;
- `#[verifier::external]` written outside `verus!` becomes a `cfg_attr`.

No exec statement of the port is edited. The original's unit-test modules are appended verbatim to
the port files they test.

**smoltcp's own tests.**

| Feature set | original | fork |
|---|---|---|
| the port's (`std alloc medium-ip proto-ipv4 proto-ipv6 socket-tcp socket-tcp-{reno,cubic,pause-synack}`) | 435 passed | 435 passed, the same 435 tests (including the 200 TCP socket tests, verbatim) |
| default (`cargo test`) | 678 passed + 7 doc tests | 698 passed + 7 doc tests |

With the default features the fork has 20 more tests: those of the Reno and Cubic modules, which the
port compiles unconditionally (NT3), and which pass.

**A consequence of NT3.** The port resolved the feature set once, with Cubic on, so
`AnyController::new()` is Cubic in the fork whatever the features. The original's default build has
neither Cubic nor Reno and uses no congestion control. Under the port's feature set the two agree.
This is the one behavioural difference the fork shows, and it comes from the feature resolution, not
from the TCP code.

**Examples.**
- `loopback` (client and server over a loopback device, through the full interface): exit 0 on both,
  with the same 117 lines of output (packet traces included), under the default features and under
  the port's.
- `loopback_benchmark` (end-to-end, with the interface, Ethernet framing and the codec; 5 runs, one
  core):
  - Under the port's feature set (Cubic on both sides): 7.98 Gb/s on the original against 8.17 Gb/s on
    the fork (+2%, in line with NT2, §6.1).
  - Under the default features: 8.19 against 7.86 Gb/s. That compares no congestion control with
    Cubic (above), not the TCP code.
- `server` and `client` need a tap device and root, and are not run.

**Differential traces** (`fork/diff.sh`, `fork/diff/src/main.rs`).
- The harness uses smoltcp's public API only. It joins two interfaces by an in-memory network that
  loses (0–19%), duplicates (0–9%) and reorders (0–29%) frames, with the MTU 576, 1500 or 9000.
- Each socket gets random buffer sizes (64 octets to 100,000), Nagle on or off, a delayed ACK, a
  keep-alive and a timeout.
- Each step, it advances time and lets each application send, receive, close, abort or reopen.
- The trace holds:
  - every emitted frame, byte for byte;
  - every application call's result, with a digest of the bytes read;
  - both states and queue lengths after each step.
- The harness is built against the original and against the fork, and the per-seed trace hashes are
  compared.

**100,000 seeds of 300 steps: every trace identical, no panic on either side.** The traces cover:
- handshakes, data with loss and reordering;
- every closing state, TIME-WAIT, aborts and reopening.

The scenarios do not include a simultaneous open (one side listens, the other connects), so TCP-06 is
not reached by them.

