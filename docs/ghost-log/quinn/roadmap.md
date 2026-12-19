# quinn-proto: roadmap

quinn-proto's stream layer is one of the four case studies added for OSDI '27 (`../case-studies/selection.md`
§0.1, user, 2026-11-03). The phase-0 study is `../case-studies/survey/round8/network.md` §3. This file is the plan
and the record of the case. It starts with phase 1 (2026-11-04).

## 0. What the case is

quinn is the most used Rust QUIC implementation (quinn-proto: 146.6M recent downloads; in Deno's and the Mullvad VPN
app's lockfiles). quinn-proto is its sans-IO core. The case covers the part of it that RFC 9000 §2–4 specifies:
streams, their states, and credit-based flow control.

- A connection multiplexes streams, each a byte stream in one or both directions, opened implicitly by the first
  frame that names it, up to a peer-advertised count (MAX_STREAMS).
- Flow control is credit-based at two levels. The receiver advertises how far each stream may go
  (MAX_STREAM_DATA) and how many bytes the connection may carry in all (MAX_DATA). It returns credit as the
  application reads, or discards on stop or reset.
- The sender never goes past either credit; the receiver closes the connection if the peer does.

It is the networking case's second protocol after smoltcp's TCP, and its flow control is the sub-protocol that
QUIC, HTTP/2 and virtio-vsock share (`network.md` §2).

## 1. Pins

| What | Pin |
|---|---|
| quinn | `aea1e538` (main, 2026-11-02; quinn-proto 0.12.0, not released), `../../../third_party/quinn.lock`, `scripts/fetch_quinn.sh` |
| Latest releases | quinn-proto `0.11.19` (`8192ed39`, 2026-09-30) and `0.11.18` (`eaec0db4`, 2026-09-14), on a release branch: not ancestors of the pin |
| Protocol | RFC 9000, §2 (streams), §3 (stream states), §4 (flow control), §19 (the frames involved) |

The streams code changes often (17 commits on `connection/streams/` since 2026-09-01), so the pin stays fixed for
the case.

## 2. Scope

The core, 2,039 code lines without tests, plus the parts of the range set it uses:

| File | Code lines | Role |
|---|---:|---|
| `connection/streams/state.rs` | 779 | `StreamsState`: stream maps, limits, connection credit, the frame handlers and frame writers |
| `connection/streams/mod.rs` | 349 | the application handles `Streams`, `RecvStream`, `SendStream`; the pending-streams queue |
| `connection/streams/recv.rs` | 301 | `Recv`: per-stream receive state; `Chunks`, the reader |
| `connection/streams/send.rs` | 201 | `Send`: per-stream send state; the byte sources |
| `connection/assembler.rs` | 284 | reassembly of received data, ordered and unordered reads |
| `connection/send_buffer.rs` | 125 | unacknowledged outgoing data, acks, retransmits |
| `range_set/btree_range_set.rs` | about 150 used | `RangeSet` (`BTreeMap<u64, u64>`): `insert`, `replace`, `min`, `pop_min` |

**Boundary.** `Connection` (`connection/mod.rs`, 3,215 lines) stays host. It calls the core once per frame and
per event (`network.md` §3.2):
- frames received: STREAM → `received`, MAX_DATA → `received_max_data`, MAX_STREAM_DATA →
  `received_max_stream_data`, MAX_STREAMS → `received_max_streams`, RESET_STREAM → `received_reset`,
  STOP_SENDING → `received_stop_sending` (its recv-only and unopened checks, about 15 lines in `Connection`, move
  into the verified wrapper);
- acknowledgement and loss: `received_ack_of`, `reset_acked`, `retransmit`, `retransmit_all_for_0rtt`,
  `zero_rtt_rejected`;
- transmission: `write_stream_frames`, `write_control_frames`;
- configuration: `set_params`, `set_max_concurrent`, `set_receive_window`, `set_send_window`;
- the application: `Streams::open/accept`, `RecvStream::read/stop/received_reset`, `Chunks::next/finalize`,
  `SendStream::write/finish/reset/stopped/set_priority`, `poll` (stream events).

**Host contracts, trusted and written down.**
- **Codec.** Frames come from `frame.rs`, trusted like smoltcp's wire layer: a decoded frame's fields are what the
  bytes say, and the writers encode the values they are given.
- **Acknowledgement and loss.** Every `received_ack_of`, `retransmit` and `reset_acked` names a frame the core
  wrote earlier, and every written frame is eventually acknowledged or reported lost (the core's callers in
  `Connection` and `spaces.rs`). A stream byte is in at most one packet in flight, so an acknowledged range is not
  queued for retransmission and a lost range is not acknowledged; nothing is acknowledged when 0-RTT data is re-sent
  (`port-audit.md` §4.4: quinn's loss detection, spurious-loss handling and probes keep this).
- **Retransmits.** `Retransmits` and `ThinRetransmits` (`spaces.rs`) are host records of what to (re)send; the
  core writes their fields and reads them back in `write_control_frames`.
- **Byte sources.** `BytesSource::pop_chunk(limit)` returns at most `limit` bytes (`ByteSlice`, `BytesArray`).
- **Libraries.** `bytes::Bytes` (the shim used by the earlier ports), `FxHashMap`, `BinaryHeap`, `VecDeque`.

Out of the first cut: datagrams, ACK frequency, connection IDs, packet number spaces, congestion control and
pacing, TLS (all outside the stream layer).

## 3. Properties (RFC 9000; phase 0 §3.3)

- **P1. Stream limit** (§4.6). Peer-initiated streams opened stay within the MAX_STREAMS we advertised, per
  direction. A frame naming a peer stream above the limit is a STREAM_LIMIT_ERROR.
- **P2. Receive credit** (§4.1). Per stream, the highest offset received (or the final size, once known) stays
  within its MAX_STREAM_DATA; the sum over streams stays within the MAX_DATA we advertised. Otherwise a
  FLOW_CONTROL_ERROR.
- **P3. Credit returned once.** The MAX_DATA we advertise is at most the initial window plus the bytes consumed
  (read, or discarded on stop or reset), each byte counted once.
- **P4. Send credit.** Bytes sent stay within the peer's MAX_DATA and MAX_STREAM_DATA.
- **P5. Final size** (§4.5). Once known it never changes, and no byte at or past it is accepted; otherwise a
  FINAL_SIZE_ERROR.
- **P6. Delivery.** Bytes handed to the application are the peer's bytes at their offsets: in order and each once
  in ordered mode, as non-overlapping ranges in unordered mode.
- **P7. Stream states** (§3.1–3.2). No STREAM frame after our RESET_STREAM; a RESET_STREAM is repeated until
  acknowledged.
- **Panic freedom** of the core, the assembler included. A bound on buffered chunks counts only if the spec carries
  it.

## 4. Bug evidence and leads (phase 0 §3.4)

Four of quinn's 13 advisories (11 in 2026) fall inside the scope, and the P3 class recurred:

| Item | Property | Status at the pin | Witness plan |
|---|---|---|---|
| GHSA-53rm: one MAX_STREAM_DATA frame opens 2^40+1 streams (0.11.0–0.11.18) | P1 | fixed by `3eb7465d` (2026-09-27) | replay on 0.11.18, gone on 0.11.19 |
| Reset then `stop()`: unread bytes credited twice; "the local connection window grew past what the peer had actually sent" | P3 | fixed by `6c69f9f4` (2026-10-20); **release 0.11.19 has it** (`Recv::stop` credits `end − bytes_read` after a reset) | replay on 0.11.19: legal input (the peer resets, then the application stops) |
| `10ba6970` (2026-09-07): stop then reset, credited twice | P3 | fixed | replay on 0.11.18 |
| #2650 (open): STOP_SENDING above the stream limit is ignored, not rejected | P1 | **open**: `insert_remote` returns early ("STOP_SENDING does not [enforce this]") | a known departure; P1 cannot close on the pin |
| GHSA-465w: five small STREAM frames panic in unordered reads | panic freedom, P6 | patched in 0.11.18 | — |
| GHSA-4w2j, GHSA-qfwj: reassembly memory | a stated bound only | fixed | — |
| #2885: ordered then unordered reads returned a stale duplicate; `RecvState::stop` underflowed | P6 | fixed `38b9f52f` (2026-10-08) | — |

New findings would come from the P3 and P6 classes, where the fixes are recent and repeated.

## 5. Phase 1 (two to three days)

1. **Pin and roadmap.** Done 2026-11-04 (this file, `third_party/quinn.lock`).
2. **Witnesses.** Done 2026-11-04 (`findings.md` Q1, Q2; `evidence/phase1-witnesses.txt`). Q1 on 0.11.19: one
   reset-then-stop credits 80 bytes for 48 used; over 100 streams the open window exceeds the configured one by
   3,200 bytes; exact at the pin. Q2 on 0.11.18: one MAX_STREAM_DATA frame makes the peer's opened-stream count
   2^40 + 1 against a limit of 128, and the application accepts streams past it; 0.11.19 rejects it. The harness
   (`scripts/bench/quinn/witness/run.sh`) appends one test to the revision's `state.rs` test module, nothing else.
3. **Spec draft.** Done 2026-11-04 (`spec.md`): `src/protocol/Quic/`, one endpoint's stream layer as an abstract
   state machine, one action per frame and per application call. P1, P2, P4 and P5 are proved from one inductive
   invariant (29 verified, 0 errors, default rlimit, no trigger notes); P3's policy is in the model and its
   per-stream bound waits for a cardinality lemma (phase 2); P6 stated; P7 a guard. Writing the final-size rules
   from §4.5 exposed lead Q4 (`findings.md`).
4. **Port boundary and first cut.** Done 2026-11-04 (`port-audit.md`): `src/ports/quinn/`, seeded by
   `scripts/port_seed_quinn.py`. The seven core files and the codec's support files compile with rustc inside the
   tla-rs crate (outside `verus!`, as smoltcp's N1). The core is 97.2% verbatim (2,253 of 2,318 code lines); the
   changes are import re-anchoring, six let chains (Rust 2024) as nested `if`s, and `thiserror` derives written out.
   The shims stand for `bytes`, `rustc_hash`, `tinyvec`, and the host's `Retransmits`, `State` and
   `TransportParameters` fields. The changes for `verus!` (the handles, `Chunks` and its `Drop`, std collections,
   closures) are listed in `port-audit.md` §5; none changes logic.
5. **Decision: go** (2026-11-04). Stop conditions checked: the port needs no logic change (the first cut changes
   imports, let chains and derives only; the `verus!` changes of `port-audit.md` §5 move code into methods behind
   shells, as kad's and smoltcp's did); P1, P2, P4 and P5 took a day and P3 needs one cardinality lemma, so the
   spec's proof is well under two weeks; the core separates from `Connection` at one call per frame. rumqttc stays
   the backup. Phase 1 also found Q4, a new conformance bug (`findings.md`).

## 6. Port boundary (phase 1)

- **Verified core:** `StreamsState`, `Recv`, `Send`, `Chunks`' state machine, `Assembler`, `SendBuffer`, `RangeSet`,
  and the application handles' bodies.
- **Trusted support, carried verbatim:** `VarInt`, `StreamId`, `coding`, `TransportError`, the frame types and the
  stream frames' encoders (the codec, as smoltcp's wire layer).
- **Host (quinn's own code, not ported):** `Connection` and its frame dispatch, `spaces.rs` beyond the fields the core
  touches, packet assembly, timers, congestion control, crypto. The contracts of §2 hold at this boundary.
- **Shells:** the public `Streams`, `RecvStream`, `SendStream` and `Chunks<'a>` keep quinn's API and `Drop`, and call
  the verified methods (phase 2).

## 7. Performance route

quinn's `perf/` (quinn-perf: bulk and many-stream transfers, with a `noprotection` mode that leaves out crypto) and
`bench/`, with the fork swapped in through `[patch.crates-io] quinn-proto`. Deno or Mullvad's MASQUE proxy as a
real deployment if needed.

## 8. Phase 2 (the full case, to about 2026-11-24)

| Step | What | Done when |
|---|---|---|
| Q2 | the core into `verus!`, file by file: the range set, the send buffer, the assembler, `Recv`/`Send`, `StreamsState`, the handles and `Chunks` behind shells (`port-audit.md` §5); std collections specified (T7) | every core function inside `verus!` with its panics proved absent or logged |
| Q3 | the coupling: an abstraction from `StreamsState` to the spec's `Endpoint`, and every entry point refining `endpoint_step` (the ghost-log method's state and I/O match, as the earlier cases) | each entry point's contract states the spec step it takes |
| Q4 | the spec's remaining proofs: P3's per-stream bound (cardinality of the delivered set), P5's transition form, P6 | proved |
| Q5 | findings through verification: Q1's class and Q4 shown as refinement failures on the original code, then fixed in the port and verified; Q3 (#2650) as a known-bug row or a fix | each with its witness and the proof that the fix closes it |
| Q6 | fidelity and performance: the fork (the core mounted into quinn), quinn's own tests, quinn's `perf` and `bench` against the original | tests pass; a performance table like the earlier cases' |
| Q7 | the gate and the paper row (stars, verbatim, spec/impl/proof/audit lines, contracts, bugs) | gate green, merged |

**Q2 status (2026-11-04).** Inside `verus!` and verified (all quinn modules: 158 verified, 0 errors, no trigger notes;
`port-audit.md` §4.3-§4.14): the range set, the send buffer, `Send`, `Recv`, `Side`/`Dir`/`StreamId`, and
`StreamsState` except the frame writers. That covers the receive path, the connection-level credit, the stream counts,
the send path (acknowledgements, losses, resets, STOP_SENDING, MAX_STREAM_DATA, the connection-blocked list), `poll`,
`set_params` and 0-RTT. Findings Q4 (second consequence) and Q5 were found through verification and are fixed in the
port (F-Q4, F-Q5); Q6 is contract-exposed. Remaining for Q2 (all three done by 2026-11-05; Q2 is complete):
1. **Done 2026-11-05 (`port-audit.md` §4.15): the frame writers** (`write_control_frames`, `write_stream_frames`). They need specifications for the codec
   (`BufMutExt::write`/`write_var`, the frame encoders, `put_slice`), the `FrameType` constants (generated by a macro
   in `frame.rs`), `ThinRetransmits::get_or_create`, and a 1a row for the frame counters (`FrameStats`). Two writes
   are open: MAX_STREAM_DATA's value can reach 2^62 after more than ~2^62/9 bytes on one stream, and MAX_STREAMS's
   only with a stream limit near 2^62. Both are unreachable in practice and become 1a rows or contracts.
2. **Done 2026-11-05 (`port-audit.md` §4.16): the handles** (`streams/mod.rs`: `Streams::open`/`accept`,
   `RecvStream`, `SendStream`, with `insert_local`) and **`Chunks`**. They went into `verus!` verbatim, not
   restructured: the Verus release in use verifies structs with `&mut` fields. Only `Chunks`' `Drop` stays outside,
   a one-line shell. `SendStream`'s `finish` and `reset` carry Q6's contract (opened or accepted streams only).
   All quinn modules: 211 verified, 0 errors, no trigger notes.
3. **Done 2026-11-05 (`port-audit.md` §4.17): the assembler's bodies.** Verified, and `bytes_read <= end` (nothing
   delivered twice) is a proved lemma, no longer a pending axiom. New host contract: a frame's payload is below 2^16.
   All quinn modules: 259 verified, 0 errors, no trigger notes. **Q2 is complete.**

**Q3 status (2026-11-05).** Design in `coupling.md` (ghost log on the shared core, the views, who closes what, and the
predictions of §6, fixed before instrumentation; plan Q3-1..Q3-7).

- **Q3-1 to Q3-3 are done:** the ghost log, the views and `rel`, and reception (all six frame handlers; gate green at
  7c9913df).
- **Departures and decisions:** `coupling.md` §8.1–§8.5. They are findings Q7 and Q8 and the `Close` widening.
- **Q3-4: the step-taking calls are done.** Open, write, finish, reset, stop, the reset query and the window are
  coupled (§8.6). The write path takes the send side's content view early (`spec_data`).
- **Q3-4: still open.**
  - The reads (`Chunks`) move to Q3-6. `Read`'s guard (the bytes have arrived and were not delivered) needs the
    assembler's content view.
  - Of the calls that take no step, the application and configuration ones keep `rel` (§8.6, part 3). The
    acknowledgement and retransmission ones come with emission (Q3-5).
- **Q3-5: the control frames are done** (§8.7).
  - D20 and D21 are premises.
  - D8 is a spec widening: MAX_DATA is bounded by the largest window configured.
  - QW is finding Q9.
  - STREAM frames are done (§8.8). Their data clause is Q3b's.
  - Acknowledgements and retransmission are done (§8.8, part 3). Q3-5 is complete.
- **Next: Q3-6 (Q3b, contents).**
  - The send side: the unacknowledged segments hold `out[base..]`. Done (§8.9). That `buf` holds a STREAM
    frame's data is Q3-7.
  - The receive side: the assembler's buffers against `data` and `delivered`. Done (§8.11; D14 a premise, as
    predicted).
  - The reads (`Chunks`: `Read`, `ReadAny`, `Free`). Done (§8.12). Q3-6 is complete, and every entry point but
    0-RTT is coupled (gate green at 4227907f, 9,122/0).
- **Q3-7 (IOMatch).** The application's data is done (§8.13): reads and writes. Emission is done (§8.14): the bytes
  written are the logged frames' encodings, through trusted codec contracts.
- **Q3 is complete.** Every entry point but 0-RTT is coupled, with its IOMatch. Gate green at e0148e2f (9,127/0).

**Q4 status (2026-11-06).** P3, P5's transition form and P6 are proved (`spec.md` §4). P6 is proved on a new
two-endpoint model (`dist.rs`, `delivery.rs`). Q4b discharges premise D14 for a peer that follows the spec
(`coupling.md` §8.15): every STREAM frame such a peer emits agrees with what the receiver stored. **Q4 is complete.**
Next is Q5: witnesses and fixes for findings Q7, Q8 and Q9.

**Q5 status (2026-11-06).**
- Q7, Q8 and Q9 are witnessed on the pin and on 0.11.19 (W7–W9, `evidence/q5-witnesses.txt`).
- Upstream searches found no report or fix for any of them.
- Q8 and Q9 are fixed in the port (F-Q8, F-Q9) and verified without their masks. The same fixes as a patch on the pin
  make W8 and W9 pass, and quinn-proto's tests pass with them.
- Q7 stays a premise (decision of 2026-11-05).
- Q1's class is shown as a refinement failure. On a diagnostic copy with 0.11.19's `Recv::stop`, exactly one error
  appears: `RecvStream::stop`'s coupling, at P3's bound. It goes away when reset streams are excluded
  (`evidence/q5-verus-q1.txt`).
- Q4 and Q5 were fixed in Q2 (F-Q4, F-Q5). Q3 (#2650) is the known-bug row under the premise `peer_id_ok`, with Q7.
- **Q5 is complete.**
- Gate green at 386323f7 (Q4): 9,171 verified, 0 errors.

Next is Q6: the fork, quinn's tests and performance.

**Q6 status (2026-11-06).**
- **The fork.** `scripts/bench/quinn/fork/make_fork.sh` builds quinn at the pin with the verified core
  (`perf.md` §1).
- **quinn's own tests.** All pass on the fork, and the results are identical to the original's: quinn-proto 349 + 3,
  quinn 36 + 1.
- **The witnesses.** On the fork, the fixed findings pass and Q6 and Q7 still fail, as expected.
- **Performance, measured locally** (`perf.md` §3):
  - equal within noise on multi-stream and request workloads;
  - single-stream bulk with crypto is 2–3% slower;
  - instruction counts are within 0.4%;
  - the gap is attributed to code layout, by a control build and by cache simulation.
- **Q6 is complete**, unless dedicated-machine numbers are wanted. Next is Q7: the gate, the paper row, and the merge
  (step_contracts entries).

**Q4c (planned 2026-11-06, found while preparing Q7's paper row).** quinn has the per-endpoint refinement (each
entry point's records are spec steps, `log_inv`) and the two-endpoint model (`dist.rs`, P6), but no theorem that
joins them, as the other cases' `compose.rs` do. Plan: `src/protocol/Quic/compose.rs`, quinn as an instance of
the library's composition (`ghost_log_compose::ComposeProtocol`) and run theorem (`ghost_log_run::RunProtocol`).
- **The instance.** Two nodes, each with its own configuration and fresh initial endpoint. One segment is one
  endpoint step of `dist::next`. The environment premise is that a consumed frame is in the network from the other
  side.
- **The theorems.**
  - `theorem_compose`: the endpoints' certified logs, interleaved by an admissible schedule, form a behavior of
    the model.
  - `theorem_run_safety`: for every run in which each endpoint runs one call at a time and every frame consumed
    was emitted earlier by the other side, there is such a schedule, and at every point both endpoints satisfy
    `inv` (P1–P5) and every read delivers the peer's bytes, each offset once (P6).

The port's `coupled_live` gives each endpoint's `log_inv` from a fresh endpoint, so the theorem applies to the
code's ghost logs.

**Q4c status (2026-11-06): done.**
- `compose.rs` (10 verified, 0 errors, no trigger notes): `theorem_compose`, `theorem_compose_safety`,
  `theorem_run_safety`, and the bridge from the port's certificate (`lemma_fresh_side`, `lemma_certs_ok`).
- Composition needed no change to the library or to the port.
- **The port-level statement** (`state.rs`, `theorem_port_run`, as smoltcp's): take a client's and a server's
  `StreamsState`, both coupled, whose ghost logs form a run (`run_ok`). Then there is a schedule of their calls such
  that:
  - the logs form a behavior of the two-endpoint model;
  - P1–P6 hold at every step;
  - the behavior ends at the endpoints the two hold now (`spec_g`), which satisfy `inv`.
  The proof uses new closed accessors `spec_g0`/`spec_gc`. compose + state: 92 verified, 0 errors, no trigger notes.

**Q7 status (2026-11-06).**
- **main merged into the branch** (`635e7761`, no conflicts): the step-contract checker, A19, TiKV perf and O11-1.
- **The step contract.** quinn is in `scripts/locality/step_contracts.py` (`theory/contract-framework.md` §8.2). It has
  29 steps. The send half is stated at the two frame writers, the receive half at the six reception handlers, and the
  application calls state their own data and results. The open gaps are 0-RTT's two steps, which are outside the
  coupling. `--check` finds no new gap.
- **The run theorem.** `compose.rs` and `theorem_port_run` (Q4c).
- **The paper row.** On branch `paper-numbers` (`088ecc43`, `docs/ghost-log/paper/numbers/quinn.md`):

  | Spec | Safety | Instance | Impl-side proof | Impl | Trusted | Unverified | Audit |
  |---:|---:|---:|---:|---:|---:|---:|---:|
  | 627 | 1,598 | 539 | 6,284 | 2,377 | 737 | 771 | 353 |

  - Retention 90.3% (`scripts/port_diff_quinn.py`).
  - Bugs 6, of which 5 new; the contract column 1 (Q6, new).
  - The classification of the gate conditions is proposed there, for the author to confirm.
- **Gates.**
  - `7f2f353a` (main merged, compose): green, 9,202 verified, 0 errors, no new step-contract gap.
  - `6ad39daa` (with `theorem_port_run`): green, 9,205 verified, 0 errors, no new step-contract gap, all six jobs.
- **Left:** the author's confirmation of the classification, and the merge into main (the user's decision).

## 9. Q8: the case on the current framework (planned 2026-11-16; the user's six points)

The user asked (2026-11-16) to bring quinn and delta-rs to the framework as it stands on main: (1) ghost state
behind an interface, (2) IOMatch complete, (3) a network wrapper, (4) tickets with permissions where there are
tickets, (5) the segment certified as an action before its message is sent, the close showing only that what was
permitted was recorded, (6) the composition theorem to a refinement of the distributed spec. Where quinn stands
and what each step does:

| Point | Before | Step |
|---|---|---|
| 1 | `glog`, `g0`, `gc`, `g`, `gon` are plain ghost fields of `StreamsState`; 16 assignments to `glog`, 14 to `g` | **Q8-1.** `glog` becomes a `Tracked<GLog<QuicP>>` (A21): its start state is `g0` and its constants `gc`, so those two fields go (they are the handle's `start()` and `consts()`). The appends are `extend_closed` under the ghost condition `live`; `set_params` installs the handle (the log is empty there). `g`, the spec endpoint the code is coupled to, equals the replay of the log by the coupling; it stays a field in Q8-1 and is derived from the log if the proofs allow (Q8-1b). |
| 2 | Frames in and frames out are tied to the log by contracts (`logged_recv`, `logged_emits_io`); there is no record of what was handed in and out, so the run model's two halves hold by construction (as for smoltcp before A21-7) | **Q8-2.** Two I/O records, `recvd` and `sent` (`GHist`): the frames the host handed to the receive entry points and the frames written for it. IOMatch is then the library's `recvs_read` and `sends_recorded`, and quinn is an instance of the run model (`theorem_exec_quinn`), not only of the run theorem over stamps. |
| 3 | A frame is encoded into the caller's buffer by the frame type's own `encode` | **Q8-3.** One send interface per frame kind the stream layer emits (reset, stop, the four limits, stream): it requires the frame to stand in the log as the last segment's `Send`, appends it to `sent`, and encodes it. |
| 4 | No tickets: every segment is recorded whole and closed | nothing to do; stated in the doc |
| 5 | At several emission sites the frame is encoded first and the segment recorded after | **Q8-5.** Each site in the order of the send rule: the step is shown to be the spec's (`lemma_emit_*`), the closed segment is recorded (`extend_closed`: the handle requires the log with it to refine), then the frame is handed to the send interface. |
| 6 | `theorem_port_run`: the library's composition and run theorem over two endpoint logs | **Q8-6.** kept; the run-model instance of Q8-2 is added beside it (`ports/quinn/exec_bridge.rs`). |

Order: Q8-0 main merged into the branch (done 2026-11-16, 4 conflicts, all "both sides"), Q8-1, Q8-5 with Q8-3,
Q8-2, Q8-6, then the gate, the audit of the six points, and the merge into main when the user says so.

**Record (2026-11-16).**

- **Q8-1** (`ffdb0735`). `glog` is a `Tracked<GLog<QuicP>>`; the 25 appends go through one helper (`couple::glog_rec`,
  since Q8-2) under the ghost condition `live`; `set_params` installs the handle from the fresh endpoint and the
  constants, which are no longer fields. Each append site reveals `coupled_ghost` (the handle asks for the log with
  the segment to refine, which the opaque predicate held).
- **Q8-3, Q8-5** (`02ad2a82`, `64e26daa`). The six emission sites are in the send rule's order. For STREAM only the
  log's extension precedes the header: the stream is mutably borrowed until its data is copied, so the coupling of
  the code to the spec endpoint (`rel`) is restored after the copy, as it was. A send interface requires
  `sent_last(log, f)`: the frame is the send of the log's last segment. While the coupling is not live (before
  `set_params`, or after the spec closed the connection) nothing is recorded and the interface asks nothing, as the
  coupling itself does.
- **Q8-2** (`6e9c9f92`). `gsent` and `grecvd`; `couple::io_rec` (the send record is the log's sends, the receive
  record the frames its segments consumed, both read with the library's `picks`) is a clause of `coupled`. The
  receive record grows with the log in `glog_rec`; the send record in the send interface, so at an emission site
  `coupled` is re-established after the send.
- **Q8-6** (`ca3c2335`). `streams/exec_bridge.rs`: `QuicWire`, `q_call`, `q_run`, `theorem_exec_quinn`. The two
  halves of IOMatch at a boundary are derived from `io_rec`, not read off the log.
- **Point 4** (tickets): none; every segment is recorded whole and closed, and the handle's `extend_closed` is the
  certification (the log with the segment refines).
- **Left as it was:** `g` (the spec endpoint the code is coupled to; `coupled` says it is the log's replay) and
  `gon` are plain ghost fields. The three BLOCKED frames (`STREAMS_BLOCKED`, `DATA_BLOCKED`, `STREAM_DATA_BLOCKED`)
  are outside the spec and are written as before, with no segment and no interface.
- **Gate.** Green at `64e26daa` (Q8-0, Q8-1, Q8-3, Q8-5): 9,980 verified / 0 errors, no trigger notes; logs
  `~/gate-logs/quinn-64e26daa`.
- **Final gate.** Green at `fa95f8e7` (all of Q8, with the census entries for `gsent` and `grecvd`): 6/6; rolling
  9,990 verified / 0 errors, no trigger notes; logs `~/gate-logs/quinn-fa95f8e7`. Not merged into main.
- **Merged into main (2026-11-17, the user asked).** With delta-rs (branch `merge-quinn-delta`, no conflicts); gate
  green on the merged tree `081ea03d`: 6/6, rolling 10,247 verified / 0 errors, no trigger notes (logs
  `~/gate-logs/merge-qd-081ea03d`). In the merged crate `received_max_stream_data` exceeded its resource limit
  (30, now 60), as did raft-rs's `RawNode::ready` (20, now 40); neither proof changed.

## 10. Q9 (A24 step 1, 2026-11-21): the I/O records on the library's wrapper contract

Why: `theory/contract-framework.md` §8.5. The run model reads quinn's two records, and `io_rec` (in `coupled`) ties
them to the log, but no step stated what its own I/O did to them: the step-contract checker reached the I/O names
only through the invariant, and the records were `GHist`s any code in the module could push to.

What changed (no executable line):

- `StreamsState::gsent` and `StreamsState::grecvd` are `ghost_log_io::IoRec<qt::Frame>`. The send record is extended
  only by the six `send_*` wrappers (`cross(seq![f])`), the receive record only by `couple::glog_rec`, which records a
  segment together with the frame it consumes (`cross(recv_seq(r))`, empty for a segment that consumes none).
  `scripts/io_boundary_lint.py` lists them and fails the gate on any other extension, on a fresh record outside
  `new` and `set_params`, and on another `IoRec` field.
- Each send wrapper states the library's contract: `live ==> sent_gains(old, new, seq![f])`, `!live ==> sent_same`.
- Every step states both directions, through the growth predicate it already states: `logged_recv` and
  `logged_recv_free` (the handlers: nothing written, `recvd_gains(.., seq![f])` with `f` the frame handed in),
  `logged_emits_io` (the two writers: `sent_gains(.., wframes(ws))`, the frames whose bytes the buffer gained, and
  nothing received), `logged_app`, `logged_stop`, `logged_read`, `logged_free`, `gsame` (no I/O). `set_params` states
  that the records start empty; `zero_rtt_rejected` and `retransmit_all_for_0rtt` (outside the coupling) that they
  are unchanged.
- One lemma, `couple::lemma_io_grows`: a run of segments moves the send record by the frames they send and, when
  none consumes a frame, leaves the receive record. The two writers call it at their end.
- `scripts/locality/step_contracts.py`: quinn is strict (`strict_io`): 29 steps, every one stating each direction,
  the gain at the two writers and the six handlers. Its accepted send and receive gaps are gone.

- *Against the log, in the library's form (2026-11-23, branch `quinn-iomatch-step`; theory/contract-framework.md
  §8.6).* The steps already tied the records' gain to the log in their own words (`rec_sends(rs) == wframes(ws)`,
  the reception segment of `f`). They now state it as the library's equal forms: `logged_recv` and
  `logged_recv_free` hold `recvd_equal` with the frame the logged reception segment consumes, `logged_emits_io`
  holds `sent_equal` with the frames the new records send; the reading is the identity (`as_is`). `glog_rec` ensures
  the receive half, so no handler changed; the two writers call `lemma_sent_equal_as_is` after `lemma_io_grows`.
  The step check marks the eight I/O steps `=log` (`log_io`). No executable line changed.
  *Gate* on `05cf4d47`: all six jobs pass, 10,598 verified, 0 errors, 0 trigger notes; controls 8 of 8 rejected
  (`scripts/quinn_io_negative_controls.sh`). Merged with `origin/main` `b38a22c0` (smoltcp's and Qdrant's steps)
  at `dbc6fbe7`: all green, 10,606 verified, 0 errors, 0 trigger notes. Logs in
  `~/gate-logs/quinn-iomatch-step-05cf4d47` and `-dbc6fbe7`.

What it settles from §8.5: the equation now reaches the public steps (it stopped at `io_rec`); the INTERNAL_ERROR
branch of `received` states the frame handed in (its `logged_recv` carries it); the receive record has one writer.

What stays as it was, and why:

- *The STREAM payload.* `send_stream_meta` records the frame and writes its header; the caller copies the data
  bytes after it (the stream is borrowed until then). This is not a path past the record: the frame recorded is the
  whole frame, and `logged_emits_io` states that the bytes appended are the frames' encodings, header and data
  (`wires_ok`, `wire_of`). Moving the copy into the wrapper would change the code.
- *The BLOCKED frames* (`STREAMS_BLOCKED`, `DATA_BLOCKED`, `STREAM_DATA_BLOCKED`) are outside the spec and are not
  recorded. `logged_emits_io` says the buffer *begins with* the recorded frames' encodings (`is_prefix_of`), so a
  BLOCKED frame written after them is not claimed. That is a scope statement, listed in §5.
- *A handler whose premise fails* (D1, D5, D10, D14, D19 in §5) states only `wf`: the coupling is not claimed there,
  and neither is the record. That is the gate, not the record.

Verified (default rlimit): `streams::state` 88/0, `streams` 210/0, `streams::couple` 60/0, `streams::recv` with
`streams::exec_bridge` 27/0. The step-contract check: quinn's 29 steps with no gap; the crate's listed gaps 123 -> 73
(quinn's 50 accepted send and receive gaps gone).

Negative controls (`scripts/quinn_io_negative_controls.sh`, five). The first run rejected the three record controls
(the MAX_DATA wrapper records nothing: `send_max_data` fails; a consumed frame not recorded: `glog_rec` fails; a
handler that says nothing was handed in: `received_max_data` fails) and found two things wrong with the controls'
own checks:

- *The writer control* did fail (`write_control_frames`, one error), but `--verify-function` took seven functions
  and the script asked for "0 verified, 1 errors". It now takes any error and names where it is.
- *The lint control* was accepted: `scripts/io_boundary_lint.py` looked for `.cross(` only on lines naming `sent`,
  `recvd` or `rec`, so quinn's `gsent` / `grecvd` were never read. The lint now reads every `.cross(` (and fails on
  any other method of that name in the crate, which would make that reading wrong); by hand, the control is then
  reported (`reset_acked`). This is what the control is for: without it the lint would have passed on quinn while
  checking nothing.

The second run (`4acc7924`) rejected all five: `send_max_data`, `glog_rec`, `received_max_data` and
`write_control_frames` fail, and the lint reports `reset_acked` (log `~/gate-logs/quinn-io-4acc7924/negative-controls.log`).

**Gate.** Green at `4acc7924`: format, lint, rolling (10,403 verified / 0 errors), drift and mako in the full run; the
test job failed there once in the transpiler's `test_election_recursive_functions_generate_loop_code`, which writes
a fixed path in the system temporary directory and so collides with another gate running at the same time, and
passed when rerun alone on the same tree (353 / 0). One trigger note, `src/ports/qdrant/reshard.rs:511`, on main
before this branch. Logs `~/gate-logs/quinn-io-4acc7924`. Not merged into main.

