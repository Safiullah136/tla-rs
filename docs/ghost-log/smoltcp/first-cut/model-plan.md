# smoltcp: model and proof contract

The target is a decoded, synchronous IPv4 TCP socket, against an independent
RFC 9293-based safety model with RFC 5961 SYN and reset protection selected.
**Universal refinement of the pinned implementation is refuted.** The executable
port retains those differences; the model does not legalize them.

RFC 9293 explicitly permits the legacy reset behavior when RFC 5961 reset
mitigation is not selected. The non-exact-RST witness is therefore a
**selected-profile counterexample**, not an unconditional RFC 9293 violation.
See [the boundary and evidence](boundary-study.md).

## 1. Independent state and actions

The specification lives in `src/protocol/Smoltcp/`, not in the port:

| File | Responsibility |
|---|---|
| `types.rs` | Independent states, endpoints, segments, 32-bit serial arithmetic |
| `socket.rs` | Ownership, receive acceptability, absolute stream coordinates |
| `trans.rs` | ACK/control decisions, total socket transition, replies, trimmed-byte insertion |
| `finish.rs` | ACK arithmetic and transmit-history accounting proofs |
| `safety.rs` | Receive/store/read/FIN invariants and atomic-tail preservation |
| `history.rs` | Two-endpoint event replay and ordered read-return prefix theorem |

`process_spec` is total over its decoded input. It is a safety abstraction, not
a formalization of every TCP option, congestion algorithm, or standards
requirement. The assembly decisions `drop`, `contig_len`, `holes_after`, and
`new_iss` are explicit parameters. Their legal domains are proof obligations,
not arbitrary answers that a caller may assume.

The selected receive rules distinguish:

- socket ownership from sequence acceptability;
- synchronized SYN protection from ACK validation and receive-window rejection;
- exact RST, non-exact in-window RST, and out-of-window RST;
- SND.NXT (transmitted frontier) from the queued transmit-buffer end;
- an ignored stale ACK from discarding the packet's acceptable text;
- payload insertion from the later consumption of its FIN sequence slot;
- application bytes from data received after the stream's FIN.

The unscaled window is anchored by the last advertised ACK/window. Urgent-data
semantics, timestamp/scale negotiation, and send-window update-order metadata
are outside this safety abstraction. Reply timing is represented by a
challenge-readiness parameter, not a network scheduling theorem.

## 2. Stream coordinates and invariant

The receive model retains a map of received bytes, including already consumed
bytes. `rcv_read` counts **only successful application-byte reads**; `rx_len`
counts allocated unread bytes. FIN is a separate Boolean and end marker.

For first-data sequence `IRS` and absolute frontier `N`, the wire value is
`(IRS + N) mod 2^32`. Incoming values are lifted relative to the **current**
frontier:

```
rcv_off(seq) = rcv_nxt + seq_signed(seq, rcv_nxt_seq)
rcv_nxt     = rcv_read + rx_len + (rcv_fin ? 1 : 0)
```

A connection's total byte count need not fit in a half-space. Only the current
segment/window comparison has the honest half-space premise. The
`current_receive_epoch` proof guards against erroneously lifting every packet
relative to the initial IRS.

`sock_ok` states that allocated bytes are present, all stored bytes agree with
and lie inside the peer's emitted stream, unread allocation fits capacity,
FIN bounds every stored byte, and the signed SND.NXT-minus-SND.UNA distance
stays within a half-space. `store_guard` also requires coverage of an assembler's
entire reported contiguous run: gap filling may expose older buffered bytes,
so `contig_len <= current_payload_len` would be wrong.

`finish_guarded_ok` and `table_common_guarded_ok` preserve that invariant under
the ACK, clipping, assembler, and authentic-FIN guards. `delivered_prefix` and
`read_append` relate byte reads to the peer stream; they do not establish the
native guards by themselves.

Regression proof cells cover SYN sequence accounting during active/simultaneous
open, frontier-relative receive epochs, SYN protection before window rejection,
and acceptable data carrying a stale ACK. These constrain model behavior,
not source text or incidental default settings.

## 3. Physical link and erased records

`src/ports/smoltcp/` is executable code decoded from the pin. It does not call
an executable specification or the native crate. `coupling.rs` is included
only by the proof root; the standalone port driver has no model dependency.

`represents` relates real state/tuple, allocated RX bytes, queued TX bytes,
sequence cursors, receive capacity, FIN, and advertised-window fields to the
model. In particular:

```
physical_receive_base = (IRS + rcv_read + (rcv_fin ? 1 : 0)) mod 2^32
```

The `send` and `recv` decorators call the real handlers, then record the actual
accepted send prefix or actual bytes copied from the physical RX ring. Error
returns stutter. Model state and records are `Ghost` values and are erased;
there is no runtime payload clone or model-supplied read result.

The I/O journal spans an I/O-only epoch. After a network/control step changes
the socket model, a caller must establish the new represented checkpoint;
the I/O-only replay cannot pretend that an unrecorded packet was an I/O event.
The mixed two-endpoint history below has separate packet/control events.

Positive processing cells link a transmitted ACK and an in-order data packet
to the independent atomic transition. Four negative cells invoke the **actual
port handler** and prove `!process_refines`: synchronized SYN, non-exact RST,
unsent ACK, and post-FIN text. The native traces demonstrate those pre-states
and decisions without injecting socket sequence fields.

This is not a universal packet-processing coupling. `represents` does not yet
identify every pending unallocated byte with the model map; native overlap/gap
comparison and the assembler's interval theorem are not a substitute for such
a proof. The failed RFC obligations are evidence, not assumptions or exceptions
inserted into the model.

## 4. Two-endpoint theorem

`history::Pair` maintains both sockets, immutable send histories, successfully
emitted stream prefixes, recorded packets, and ordered application outputs.
Events are `Send`, `Emit`, `Arrive`, `Read`, `Close`, and `Fin`.

An arrival selects a slice of a **previously recorded emission**. Arbitrary
loss, duplication, and reordering are permitted; payload forgery, cross-
incarnation aliasing, and scheduling fairness are not asserted. Emission
extends the sent prefix only without a gap. FIN requires the sender's stream
to be complete and the receiver's data frontier to reach that end.

`two_endpoint_prefix` proves, for every legal replay prefix:

```
left_out  is a prefix of right_sent
right_out is a prefix of left_sent
```

Read events contain returned bytes and require their correspondence to the
current allocated data. The physical `recv` contract and `read_prefix` lemma
supply that equality for represented source reads.

The theorem is **conditional on legal/refined histories**. Neither it nor the
native differential run proves that all native executions satisfy those
conditions. The target RFC refinement is false; native end-to-end byte-stream
safety is not claimed as a corollary.

## 5. Reproduction

From the repository root, with the tested Verus binary on `VERUS`:

```bash
VERUS=/path/to/verus scripts/verify_smoltcp.sh --no-cheating
python3 scripts/bench/smoltcp/controls.py --verus /path/to/verus
python3 scripts/bench/smoltcp/conformance.py --verus /path/to/verus
```

The first command verifies model, executable core contracts, and coupling.
The second inverts each counterexample's postcondition in temporary files and
requires a proof rejection. The third compiles the port with verification and
compares actual native/port snapshots; its JSON report includes source hashes
and complete witness snapshots. The original source export is not modified.

Measured with Verus `0.2026.08.30.b432e82` and Rust `1.97.1`: the integrated
`--no-cheating` run verified **132 obligations with zero errors**. All four
negative controls failed at their inverted postconditions. The verified port
matched the pinned native implementation on **51 scenarios / 1,337 commands**.
See [boundary-study.md](boundary-study.md#fidelity-and-verification-evidence)
and [native-evidence.json](native-evidence.json) for the recorded findings and
claim boundaries.

Normative sources: [RFC 9293 §3.10.7.4](https://www.rfc-editor.org/rfc/rfc9293.html#section-3.10.7.4),
[RFC 5961 §3.2](https://www.rfc-editor.org/rfc/rfc5961.html#section-3.2),
and [§4.2](https://www.rfc-editor.org/rfc/rfc5961.html#section-4.2).
