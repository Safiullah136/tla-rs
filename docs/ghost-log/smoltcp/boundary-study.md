# smoltcp socket boundary and findings

## Result and target

Pin: [`87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9`](https://github.com/smoltcp-rs/smoltcp/tree/87b463f50c15f30e4cd2e2725a3bcd5cb883e4d9),
recorded in `third_party/smoltcp.lock`.

The pinned original and decoded port exhibit four counterexamples to the
selected RFC-based model. **The universal refinement target is false.** The
source is preserved; neither trusted proof bodies nor model exceptions are
used to turn a counterexample into a proof.

The independent model proves byte-prefix safety under its legal history and
storage/ACK/FIN guards. This does **not** establish native end-to-end byte-stream
safety. A protocol-refinement counterexample also does not, by itself, prove
that an honest two-peer byte stream is corrupted.

## Native counterexamples

Each trace starts with real `Socket::new`, `listen`, SYN processing, SYN-ACK
dispatch, and ACK processing. The native test context provides ISN 10000;
no socket sequence fields are injected. The established receiver has local
UNA 10001, remote first-data sequence 20001, and capacity/window 64.

| Trace | Actual pinned decision | Independent requirement | Classification |
|---|---|---|---|
| `synchronized-syn-815` | Acceptable SYN at 20001 with ACK 10001 produces no reply and leaves ESTABLISHED | Challenge ACK, discard SYN when challenge-ready | Selected RFC 5961 SYN protection; upstream [#815](https://github.com/smoltcp-rs/smoltcp/issues/815) |
| `in-window-nonexact-rst` | RST at 20002, while RCV.NXT is 20001, closes the connection | Challenge ACK without closing | **Optional RFC 5961 reset-profile counterexample**, not an unconditional RFC 9293 violation |
| `unsent-ack` | `SEND abc`, with no dispatch, then ACK 10004 empties TX and advances UNA and the transmit cursor to 10004 | ACK > SND.NXT: ACK and discard the segment, retain unsent bytes | RFC 9293 ACK-processing divergence |
| `post-fin-data` | FIN at 20001 establishes CLOSE-WAIT; later text at 20002 is buffered and `recv` returns `abc` | CLOSE-WAIT ignores segment text after the received FIN | RFC 9293 text-processing divergence |

The transmitted-ACK control first dispatches `abc`; ACK 10004 then legitimately
dequeues it. Exact RST closes, while an out-of-window RST is silently dropped.
These controls distinguish unsent data from transmitted data and non-exact
resets from the reset cases that the profile permits.

**#851 is fixed at this pin.** `listener-rst-851-fixed` observes `accepts == false`
and the listener remains LISTEN. The survey's historical bug is not reported
as a current finding. See [the original issue](https://github.com/smoltcp-rs/smoltcp/issues/851).

RFC 9293 [§3.10.7.4](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.10.7.4)
explicitly calls RFC 5961 reset mitigation optional. Its selected checks require
an exact RCV.NXT reset or an in-window challenge; implementations not selecting
that mitigation may retain legacy reset behavior. The SYN profile follows
[RFC 5961 §4.2](https://www.rfc-editor.org/rfc/rfc5961.html#section-4.2); the reset
profile follows [§3.2](https://www.rfc-editor.org/rfc/rfc5961.html#section-3.2).
The ACK rule distinguishes SND.NXT from bytes merely queued. The seventh
receive-processing step says to ignore text in CLOSE-WAIT and later closing
states.

## Executable boundary

The port executes `new`, `listen`, explicit-address `connect`, `close`, `abort`,
`accepts`, `process`, `send`, `recv`, and `dispatch`. RX/TX storage is fixed after
construction; the assembler has four descriptors. Input payloads are borrowed;
replies describe TX slices rather than cloning them into a second buffer.

Configured boundary:

- synchronous, single-owner `&mut Socket` calls;
- IPv4, `medium-ip`, congestion control disabled;
- no async wakers, timestamps, scale negotiation, segmentation offload, or wire
  codec/checksum verification;
- capacities and payload lengths at most 65535 bytes; decoded sequence and ACK
  values below 2^32; unscaled windows at most 65535;
- one connection incarnation per pair for history composition.

MSS and SACK decisions are carried by the port. The differential snapshot format
does not compare option/header-byte encoding; it is not wire-codec conformance.
Explicit source-address selection avoids importing the interface's routing
policy into the socket proof.

Native features:

```
std,medium-ip,proto-ipv4,socket-tcp,assembler-max-segment-count-4
```

The source export remains read-only. The runner builds a disposable pinned
checkout and appends an observer module declaration, without replacing native
handlers, storage, or serial arithmetic. It verifies source identity for these
four files and reports their SHA-256 hashes:

| Native file | SHA-256 |
|---|---|
| `src/socket/tcp.rs` | `0cc24afcfec0abd375d1523fd3424904b81e474d2e2333fd0871fd7b63a4ef8f` |
| `src/wire/tcp.rs` | `7e2e1d7c7ce6263d6a09441338dc5ea515cc20a6367fd64a96f83b9b7438f9e3` |
| `src/storage/assembler.rs` | `783d0f6dbbae08f738cbbca7363f31a563ff9dad3d5f2612286ddb6a2631e97f` |
| `src/storage/ring_buffer.rs` | `c1995593174301b1f84e467215befc57c41660e22ead3d968bafcb1c44be8259` |

## Mechanism contracts and trust

| Mechanism | Required contract / claim boundary |
|---|---|
| Caller ownership | Socket mutations serialize; application buffers do not race socket storage |
| Decoding | Correct decoded endpoint, control, sequence, ACK, payload, and supported options; checksums/IP validation belong below this boundary |
| Clock | Milliseconds at most 10^9; sampled RTT timestamps precede the call; sample/smoothed RTT/variance arithmetic stays within 536870911 |
| Timer counters | Retransmit count remains below 255 before increment; bounded configured durations; no timer-overflow proof beyond this domain |
| Serial comparisons | Honest local half-space band; antipodal order is not a total order; `process` excludes the +/-65536 neighborhood around the receive frontier's antipode |
| Advertised window | Its right-edge signed distance fits the free RX region; source clipping/subtraction guards must hold |
| Dispatch arithmetic | Nonnegative source flight-size and last-scaled-window subtractions where used; pathological source panic cases are not proved away |
| Emission | Record bytes while the returned TX descriptor is still current, before later TX mutation; successful emissions, not failed attempts, enter a delivery history |
| Scheduling | Loss, duplication, and reordering may select prior emissions; no fairness or liveness theorem |
| Provenance | Byte-prefix composition uses prior same-incarnation emissions, not arbitrary invented payloads; this is not cryptographic authentication |
| Interface/wakers | No protocol-state mutation outside the owned call; route selection, IP/ARP/Ethernet, wake scheduling, and `SocketSet` fairness are outside the theorem |

The proof domain is stated in contracts, not implemented as new filters that
change native packet decisions. Source serial order at the exact half-space tie
is retained, including the surprising bidirectional `<`; the honest-order
lemma excludes that tie. Serial probes exercise both directions at zero, wrap,
and half-space.

The project-local model, port core, and coupling contain no `assume`, `admit`,
custom `external_body`, or assumed specification. Verus/vstd and their standard
Rust primitive specifications remain trusted. Driver parsing/serialization and
the native observer are host evidence tooling, not verified protocol bodies.
There is no claim about crash/restart durability or other feature combinations.

## Fidelity and verification evidence

The comparison checks every command's state, tuple, sequence cursors,
advertised/remote windows, FIN, challenge timer, ordered RX/TX bytes, assembler
ranges and pending bytes, replies, accepted ownership, and actual I/O result.
The scenario set includes active/passive/simultaneous opens, simultaneous close,
LAST-ACK, abort, RST cases, SYN, overlap, gap filling, descriptor exhaustion,
FIN with data/unread data, zero windows/probes, retransmission, ownership, and
wraparound. Twenty-four fixed seeds add reorder/overlap histories.

Measured with Verus `0.2026.08.30.b432e82` and Rust `1.97.1`:

| Check | Observed result |
|---|---|
| `scripts/verify_smoltcp.sh --no-cheating` | **132 verified, 0 errors**: independent model, source contracts, physical coupling, guard cells, and conditional composition |
| `controls.py` | Baseline verified; **all four** inverted refinement claims rejected with postcondition failures |
| `conformance.py` | **51 scenarios / 1,337 commands**, every compared native/port snapshot equal; the port was compiled with verification enabled |

[native-evidence.json](native-evidence.json) retains the measured pin, source
hashes, counts, and complete native witness snapshots. The scenario commands
and observer are checked in; the JSON is a finite-run record, not a universal
fidelity certificate.

`controls.py` first verifies the real coupling baseline. It then flips only
one counterexample postcondition from `!process_refines` to `process_refines`
in a temporary module. A postcondition failure is required for each of the four
false positive claims; neither source nor model is modified.

Proof and differential evidence are separate obligations. A finite comparison
run does not prove all port executions equal the original, and proving the
port's contracts does not prove the original Rust body. See
[model-plan.md](model-plan.md) for the conditional composition theorem and
[port-audit.md](port-audit.md) for source-to-port transformations.
