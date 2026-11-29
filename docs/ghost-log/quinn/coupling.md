# quinn-proto: coupling design (Q3)

Status: design, 2026-11-05. Written before any instrumentation, as the evidence protocol asks: the predictions in §6
are fixed here and checked later against the obligations that actually fail. The template is smoltcp's
(`../smoltcp/coupling.md`): one ghost log of spec actions per endpoint, on the shared core
(`src/protocol/ghost_log_core.rs`, `ghost_log_local.rs`).

## 0. Summary

- **One endpoint, one log.** `StreamsState` carries a ghost log of `src/protocol/Quic` actions. The coupling is
  `g == replay(glog)`, where `g` is a ghost `Endpoint` kept beside the code's fields. Every closed segment of the
  log is one `endpoint_step`.
- **The code keeps less than the spec.** The spec keeps history: every byte written (`Tx.out`), every byte received
  (`Rx.data`), the offsets delivered (`Rx.delivered`), the largest window ever configured (`window_hi`). These live
  only in `g`. The relation `rel(self, g)` ties the code's fields to `g`, and it is part of the invariant.
- **Granularity.** One frame handler closes one reception step (`Recv`), or a close on error. Each frame the writers
  put in a packet closes one `Emit`. Each application call closes its action, or two (`stop` that also frees closes
  `Stop` then `Free`). Acknowledgements, losses and queries close nothing.
- **Two stages.**
  - **Q3a, counters:** limits, credits, extents, flags, stream existence. This covers P1–P5 and P7.
  - **Q3b, contents:** a content view for the send buffer (`Tx.out`) and the assembler (`Rx.data`, `Rx.delivered`).
    This covers the data clause of `Emit STREAM` and the read guards (P6).
- **Predictions (§6).**
  - Two tolerance departures: the receiver checks the peer against its internal limits, not the advertised ones
    (D1 data, D10 streams).
  - One SHOULD the code skips (D5).
  - The known #2650 (Q3).
  - One spec guard that is too strict (D8).
  - **Two new candidates**:
    - QW: shrinking then expanding the receive window over-credits, without bound.
    - D16: a MAX_STREAM_DATA for an unopened local unidirectional stream is ignored, not rejected.

## 1. The ghost log

`src/protocol/Quic/ghost_log.rs`, on the shared core, as TCP's `src/protocol/Tcp/ghost_log.rs`:
- `QuicP: LogProtocol`, with these components:
  - `State = Endpoint`, and `Field::Ep(Endpoint)`: one whole-state `Set` per segment, as TCP;
  - `Label = QuicLabel { step, recv: Option<Frame> }`: the frame a step consumed sits in its label, where
    `action_holds` sees it;
  - `Msg = Frame` and `Consts = Config`.
- `action_holds` is `endpoint_step(c, s, s_, label.recv, opt_sent(sent), label.step)`.
- There is no clock: the QUIC spec has none.
- `Rec { step, recv, sent, post }`, `rec_entries`, `entries_of`, `chain_ok`, `run_end`, `lemma_push`, `lemma_push_chain`
  as TCP's.
- `log_inv(c, log)` is the library's `group_ok_from` on a fully closed log.

**Where the log lives.** `StreamsState` gains ghost fields, recorded in the port ledger as instrumentation (no
statement changes; erased at compile time):

| Field | What |
|---|---|
| `g: Ghost<Endpoint>` | the spec state, `replay(glog)` |
| `glog: Ghost<Seq<Entry>>` | the log |
| `gc: Ghost<Config>` | the spec constants: our and the peer's initial stream-level limits |
| `coupled_from: Ghost<bool>` | the coupling has started (at `set_params`, §5) |

The invariant `coupled(&self)` holds after `set_params`:
- `log_inv(gc, glog)`;
- `g == replay(glog)`;
- `g.closed is None ==> rel(self, g)`.

Entry points require `coupled` and `g.closed is None`. The host contract: after a frame handler returns an error,
the connection is closed and the core is not called again.

## 2. State correspondence

### 2.0 In the one format (`theory/contract-framework.md` §8.4)

StateMatch, in `StreamsState::coupled_open` (`streams/state.rs`):

```text
g().closed is None  ==>  state_match(self, recv, local_max_data, g(), c)
state_match(s, recv, local, g, c)  :=  ep_view(s, recv, g) == g          // every field [code], [replay] or [mixed]
                                       && replay_fields_inv(s, recv, local, g)   // the ties, one per non-code field
                                       && code_inv(s, c)                  // clauses of the code alone
```

All of it is in `streams/couple.rs`. `ep_view` takes the receive map and the connection credit as arguments: a read
in progress has its part out of the map and its credit not yet returned (the format's rule 5, on the code's side).
The six sequences are `[mixed]`: each part is `rx_view` or `tx_view` of its slot, and those two carry the marks per
sub-field. A record has one tie (`tie_rx`, `tie_tx`), one item per non-code sub-field. The proofs work with the
relation of §2.1–2.3 (`rel`, opaque `rel_v`). `lemma_rel_format` proves `rel_v <==> state_match`, and the three lemmas
that open or build `coupled` cross by it (§9.5).

The tables below are generated (`python3 scripts/statematch_lint.py quinn quinn-rx quinn-tx --table`; the lint
checks the marks, the ties and their order). `Rx` and `Tx` are a live part's (the slot `Some(Some(..))`). A slot with
nothing received or written yet is `fresh_rx(w)` / `fresh_tx(c)`, all code. A freed receive slot is the replay's
part with `freed` from the code. A freed send slot is the replay's part, tied by `sent_hw <= |out|`.

| `Endpoint` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `me` | code | `side_v(me)` | | |
| `rx_lb` | mixed: by sub-field and slot, `rx_view` | `Seq::new(s.next[0] as nat, \|i: int\| rx_view(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), r.rx_lb[i], s.stream_receive_window))` | `tie_rx_lb`: `&&& forall\|i: int\| 0 <= i < r.rx_lb.len() ==> tie_rx(recv.get(StreamId::spec_new(s.side, Dir::Bi, i as u64)), #[trigger] r.rx_lb[i]) &&& s.data_recvd == qe::recv_total(r) &&& local <= s.receive_window + qe::consumed_total(r) + s.receive_window_shrink_debt` | - each part's ties (`tie_rx`). when: always; relation: by sub-field. - the bytes received on all receive parts are the code's counter (the three sequences together; `tie_rx_rb` and `tie_rx_ru` name it). when: always; relation: eq (a sum). - the code's internal limit is at most the window beyond what was consumed, plus the shrink debt (the three sequences together). when: always; relation: le (a sum). |
| `rx_rb` | mixed: by sub-field and slot, `rx_view` | `Seq::new(s.next_remote[0] as nat, \|i: int\| rx_view(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), r.rx_rb[i], s.stream_receive_window))` | `tie_rx_rb`: `forall\|i: int\| 0 <= i < r.rx_rb.len() ==> tie_rx(recv.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64)), #[trigger] r.rx_rb[i])` | Each part's ties (`tie_rx`). when: always; relation: by sub-field. The two sums over the receive parts are under `tie_rx_lb`. |
| `rx_ru` | mixed: by sub-field and slot, `rx_view` | `Seq::new(s.next_remote[1] as nat, \|i: int\| rx_view(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), r.rx_ru[i], s.stream_receive_window))` | `tie_rx_ru`: `forall\|i: int\| 0 <= i < r.rx_ru.len() ==> tie_rx(recv.get(StreamId::spec_new(peer_of(s.side), Dir::Uni, i as u64)), #[trigger] r.rx_ru[i])` | Each part's ties (`tie_rx`). when: always; relation: by sub-field. The two sums over the receive parts are under `tie_rx_lb`. |
| `tx_lb` | mixed: by sub-field and slot, `tx_view` | `Seq::new(s.next[0] as nat, \|i: int\| tx_view(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), r.tx_lb[i], vi(s.initial_max_stream_data_bidi_remote)))` | `tie_tx_lb`: `&&& forall\|i: int\| 0 <= i < r.tx_lb.len() ==> tie_tx(s.send@.get(StreamId::spec_new(s.side, Dir::Bi, i as u64)), #[trigger] r.tx_lb[i]) &&& s.data_sent == out_total(r)` | - each part's ties (`tie_tx`). when: always; relation: by sub-field. - the bytes written on all send parts are the code's counter (the three sequences together; `tie_tx_lu` and `tie_tx_rb` name it). when: always; relation: eq (a sum). |
| `tx_lu` | mixed: by sub-field and slot, `tx_view` | `Seq::new(s.next[1] as nat, \|i: int\| tx_view(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), r.tx_lu[i], vi(s.initial_max_stream_data_uni)))` | `tie_tx_lu`: `forall\|i: int\| 0 <= i < r.tx_lu.len() ==> tie_tx(s.send@.get(StreamId::spec_new(s.side, Dir::Uni, i as u64)), #[trigger] r.tx_lu[i])` | Each part's ties (`tie_tx`). when: always; relation: by sub-field. The sum over the send parts is under `tie_tx_lb`. |
| `tx_rb` | mixed: by sub-field and slot, `tx_view` | `Seq::new(s.next_remote[0] as nat, \|i: int\| tx_view(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), r.tx_rb[i], vi(s.initial_max_stream_data_bidi_local)))` | `tie_tx_rb`: `forall\|i: int\| 0 <= i < r.tx_rb.len() ==> tie_tx(s.send@.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64)), #[trigger] r.tx_rb[i])` | Each part's ties (`tie_tx`). when: always; relation: by sub-field. The sum over the send parts is under `tie_tx_lb`. |
| `local_limit` | code | `qt::DirPair { bi: s.max[0] as nat, uni: s.max[1] as nat }` | | |
| `remote_limit` | code | `qt::DirPair { bi: s.sent_max_remote[0] as nat, uni: s.sent_max_remote[1] as nat }` | | |
| `max_data` | code | `vi(s.sent_max_data) as nat` | | |
| `peer_max_data` | code | `s.max_data as nat` | | |
| `window` | code | `s.receive_window as nat` | | |
| `window_hi` | replay | `r.window_hi` | `tie_window_hi`: `s.receive_window + s.receive_window_shrink_debt <= r.window_hi` | The window and its shrink debt stay within the largest window ever configured (D8). when: always; relation: le. |
| `closed` | replay | `r.closed` | `tie_closed`: `true` | when: -; relation: true. reason: `closed` is the condition StateMatch holds under (`coupled`: while the connection is open); the code's own error is tied to it where it is raised (`conn_err`, IOMatch). |

| `Rx` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `data` | replay | `r.data` | `tie_rx` | `data`, `delivered`: the assembler holds the received bytes apart from the delivered ones (`asm_dview`). when: a live, unstopped part; relation: window-eq. |
| `hw` | mixed: code until a reset; replay after | `if rs.state is ResetRecvd { r.hw } else { rs.end as nat }` | `tie_rx` | `hw` after a reset: within the final size. when: ResetRecvd; relation: bound. |
| `final_size` | code | `(match rs.spec_final() { Some(f) => Some(f as nat), None => None })` | | |
| `reset` | code | `rs.state is ResetRecvd` | | |
| `stopped` | code | `rs.stopped` | | |
| `read` | mixed: code for a live ordered part; replay otherwise | `if rs.state is Recv && !rs.stopped && asm_ordered(&rs.assembler) { asm_read(&rs.assembler) as nat } else { r.read }` | `tie_rx` | `read` outside a live, unstopped, ordered part: none. when: -; relation: true. reason: the code keeps no read index there (a stopped or reset part takes no reads; an unordered part's reads are tied through `delivered`). |
| `delivered` | replay | `r.delivered` | `tie_rx` | `data`, `delivered`: the assembler holds the received bytes apart from the delivered ones (`asm_dview`). when: a live, unstopped part; relation: window-eq. |
| `consumed` | code | `(match rs.state { RecvState::ResetRecvd { size, .. } => size as nat, RecvState::Recv { .. } => if rs.stopped { rs.end as nat } else { asm_read(&rs.assembler) as nat } })` | | |
| `credit` | code | `rs.sent_max_stream_data as nat` | | |
| `freed` | code | `false` | | |

| `Tx` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `out` | replay | `t.out` | `tie_tx` | `out`: its length is the buffer's offset; from the first unacknowledged offset on it is the buffer's data. when: a live part; relation: eq (length), window-eq. |
| `fin` | mixed: code before a reset; replay after | `if s.state == SendState::ResetSent { t.fin } else { s.state is DataSent }` | `tie_tx` | `fin`, `sent_hw`, `reset` after a reset: none beyond the view (`sent_hw` and the final size are `\|out\|`, `fin` is the replay's). when: ResetSent; relation: true. reason: the code keeps no FIN or sent offset once reset. |
| `sent_hw` | mixed: code before a reset; the replay's `out` after | `if s.state == SendState::ResetSent { t.out.len() } else { s.pending.spec_unsent() as nat }` | `tie_tx` | `fin`, `sent_hw`, `reset` after a reset: none beyond the view (`sent_hw` and the final size are `\|out\|`, `fin` is the replay's). when: ResetSent; relation: true. reason: the code keeps no FIN or sent offset once reset. |
| `peer_credit` | replay | `t.peer_credit` | `tie_tx` | `peer_credit`: the code's limit is at most it (the code raises its own only while `Ready`). when: a live part; relation: le. |
| `reset` | mixed: the code's state, and the replay's `out` for the final size | `if s.state == SendState::ResetSent { Some(t.out.len()) } else { None }` | `tie_tx` | `fin`, `sent_hw`, `reset` after a reset: none beyond the view (`sent_hw` and the final size are `\|out\|`, `fin` is the replay's). when: ResetSent; relation: true. reason: the code keeps no FIN or sent offset once reset. |
| `stop_rcvd` | code | `s.stop_reason is Some` | | |

`code_inv`: `config_ok` (the K constants against the configuration), `free_ok` (recycled receive parts are fresh),
and, for every live send part, `code_tx`: what is queued for retransmission was sent.

The subsections below are the relation the proofs work with, field by field, as it was written first.

### 2.1 Connection level

| Spec field | Code | View |
|---|---|---|
| `me` | `side` | the same side |
| `local_limit` (MAX_STREAMS received) | `max[dir]` | equal (`set_params` and `received_max_streams` raise it) |
| `remote_limit` (MAX_STREAMS advertised) | `sent_max_remote[dir]` | equal. The code's internal limit `max_remote[dir] >= sent_max_remote[dir]` is not a spec quantity (D10) |
| `max_data` (MAX_DATA advertised) | `sent_max_data` | equal. `local_max_data >= sent_max_data` is the internal limit (D1) |
| `peer_max_data` | `max_data` | equal |
| `window`, `window_hi` | `receive_window`; ghost | `window == receive_window`; `window_hi` only in `g` |
| receive totals | `data_recvd` | `data_recvd == recv_total(g)` |
| send totals | `data_sent` | `data_sent == Σ out.len()` over all send parts (the code counts bytes written, not sent; `sent_total(g) <= data_sent` follows from `sent_hw <= out.len()`) |
| credit policy | `local_max_data`, `receive_window_shrink_debt` | `local_max_data + pending_reads == receive_window + consumed_total(g) + receive_window_shrink_debt`, with `pending_reads` the bytes a live `Chunks` read and has not yet credited (0 between calls) |
| stream existence | `next[dir]`, `next_remote[dir]` | `local_opened(g, d) == next[d]`, `remote_opened(g, d) == next_remote[d]` |

### 2.2 Receive parts (for each opened id with a receive part)

| Spec `Rx` | Code (`recv` map) | View |
|---|---|---|
| present, not freed | entry `Some(None)`, `Some(Some(Free(_)))`, `Some(Some(Open(rs)))`; or out of the map inside a live `Chunks` | `None` and `Free` are `fresh_rx(credit)` |
| `freed` | no entry (opened, `id` below the count) | |
| `hw` | `rs.end` | equal unless reset (a reset stream's later frames move `hw` in the spec and nothing in the code; only `extent` is tied) |
| `final_size` | `Recv { size }` or `ResetRecvd { size }` | equal |
| `reset` | `state is ResetRecvd` | equal |
| `stopped` | `rs.stopped` | equal |
| `credit` | `rs.sent_max_stream_data` | equal (initially `stream_receive_window`, as `gc`) |
| `consumed` | `asm_read` (reading), `end` (stopped), `size` (reset) | equal at call boundaries |
| `read` | `asm_read` in ordered mode | equal while ordered |
| `data`, `delivered` | the assembler's buffers | Q3b: each buffer's bytes are `data` at its offsets; ordered: `delivered == [0, read)`; unordered: buffers disjoint from `delivered` and from each other |

### 2.3 Send parts (for each opened id with a send part)

| Spec `Tx` | Code (`send` map) | View |
|---|---|---|
| present | entry `Some(None)` (lazy) or `Some(Some(s))`; no entry once freed (all acknowledged, or the reset acknowledged) | `None` is `fresh_tx` |
| `out` | ghost | `out.len() == s.pending.offset()` |
| | the send buffer's unacknowledged segments | Q3b: they hold `out[base..out.len()]` |
| `fin` | `state` is `DataSent` (or `DataRecvd`) | equal |
| `sent_hw` | `s.pending.unsent` (first offset never sent); after a reset, the final size | equal |
| `peer_credit` | `s.max_data` | equal |
| `reset` | `state is ResetSent`, with final size `out.len()` | equal |
| `stop_rcvd` | `s.stop_reason is Some` | equal |

### 2.4 Not in the view

These are left out of the view:
- the pending-streams queue, priorities, events, `opened`;
- `next_reported_remote`, `send_streams`, `unacked_data`, `send_window`;
- `allocated_remote_count`, `max_concurrent_remote_count`, `flow_control_adjusted`;
- the `*_blocked` bookkeeping, `free_recv`, `Retransmits`;
- the assembler's layout and the send buffer's acknowledgement and retransmission sets.

## 3. Frame and error views

| Code frame | Spec frame |
|---|---|
| `frame::Stream { id, offset, fin, data }` | `Stream { id: sid(id), off: offset, data: data@, fin }` |
| `ResetStream { id, error_code, final_offset }` | `ResetStream { id: sid(id), final_size: final_offset }` (the error code is not a spec quantity) |
| STOP_SENDING `(id, error_code)` | `StopSending { id: sid(id) }` |
| MAX_DATA `n` | `MaxData { max: n }` |
| MAX_STREAM_DATA `(id, offset)` | `MaxStreamData { id: sid(id), max: offset }` |
| MAX_STREAMS `(dir, count)` | `MaxStreams { dir, max: count }` |
| DATA_BLOCKED, STREAM_DATA_BLOCKED, STREAMS_BLOCKED | none: not stream-layer state; written with no `Emit` |

`sid(id)` is `(initiator, dir, index)` from `StreamId`'s closed spec fields.

| `TransportError` code | Spec `Error` |
|---|---|
| 0x3 FLOW_CONTROL_ERROR | `FlowControl` |
| 0x4 STREAM_LIMIT_ERROR | `StreamLimit` |
| 0x5 STREAM_STATE_ERROR | `StreamState` |
| 0x6 FINAL_SIZE_ERROR | `FinalSize` |
| 0x7 FRAME_ENCODING_ERROR | `FrameEncoding` |

## 4. Who closes what

| Entry point | Closes |
|---|---|
| `StreamsState::new` | nothing. The coupling starts at `set_params` (§5) |
| `set_params` | the base case: `g = init_endpoint(side, peer's MAX_STREAMS, our MAX_STREAMS, receive_window, peer's MAX_DATA)`, `gc` from both sides' parameters, empty log |
| `received` (STREAM) | `Recv(Stream)`: `ignorable` (freed), or the frame's error, or `frame_apply` |
| `received_reset` | `Recv(ResetStream)` |
| `received_stop_sending` (with `Connection`'s two checks, which move into the wrapper) | `Recv(StopSending)` |
| `received_max_data`, `received_max_stream_data`, `received_max_streams` | `Recv(MaxData)`, `Recv(MaxStreamData)`, `Recv(MaxStreams)` |
| `write_control_frames` | one `Emit` per RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS written |
| `write_stream_frames` | one `Emit(Stream)` per STREAM frame written |
| `Streams::open` | `Open { dir }` |
| `Streams::accept`, `poll`, `priority`, `stopped` | nothing |
| `RecvStream::received_reset` (the handle's query) | `Free { id }` when it reports the reset (the code disposes of the state then; corrected in §8.6), else nothing |
| `SendStream::write`, `write_chunks` | `Write { id, bytes }` with the bytes taken (none when blocked: nothing) |
| `SendStream::finish` | `Finish { id }` |
| `SendStream::reset` | `Reset { id, final_size: out.len() }` |
| `RecvStream::stop` | `Stop { id }`, and `Free { id }` when the code frees the state at once |
| `Chunks::next` returning a chunk | `Read { id, n }` (ordered) or `ReadAny { id, off, n }` (unordered) |
| `Chunks::next` / `finalize` freeing the state | `Free { id }` |
| `set_receive_window` | `SetWindow { window }` |
| `received_ack_of`, `retransmit`, `reset_acked`, `set_max_concurrent`, `set_send_window`, `queue_max_stream_id` | nothing (no spec state changes; `rel` must be kept) |

## 5. Scope and premises

- **No 0-RTT.**
  - The coupling starts at `set_params`, and it needs no stream to exist yet. That holds on the server, which gets
    the client's parameters first, and on a client without 0-RTT, which cannot open a stream before they arrive
    (`max[dir] == 0`).
  - `zero_rtt_rejected` and `retransmit_all_for_0rtt` stay outside the coupling (their panics are proved in Q2).
  - A second `set_params` (0-RTT's remembered then actual parameters) is outside too.
- **After an error the core is not called** (the host closes the connection). A step that returns an error logs
  `close(s, e)`, and `rel` is not required after it.
- **The peer's bytes at an offset never change** (RFC 9000 §2.2 MUST NOT). The spec's `store` keeps the last copy;
  the code keeps the first (unordered) or both (ordered). Only Q3b needs the premise (D14).
- The host contracts of Q2 stay: the codec, acknowledgement and loss, the datagram-sized payload, and Q6's
  `may_close`.

## 6. Expected failures (predictions, before instrumentation)

| # | Spec clause | Site | Why | Expected classification |
|---|---|---|---|---|
| D1 | `data_error`: `recv_total + grow > max_data` (MAX_DATA advertised) | `received`, `received_reset` → `credit_consumed_by(.., self.local_max_data)` | the check uses `local_max_data`, which reads and window expansions raise before a MAX_DATA announces it | code violates: a peer exceeding the advertised MAX_DATA (RFC 9000 §4.1 MUST: FLOW_CONTROL_ERROR) is accepted up to the internal limit. A tolerance departure: premise "the peer respects the advertised limit", or a widening of the check to the internal limit with P2 restated |
| D10 | `recv_id_error`: `index >= remote_limit` | `validate_receive_id` uses `max_remote` | as D1 for stream counts: `ensure_remote_streams` raises `max_remote` before MAX_STREAMS announces it (RFC 9000 §4.6: "exceeding the limit it has sent" MUST be STREAM_LIMIT_ERROR) | as D1 |
| D5 | `data_error` on a reset stream: data past the final size is FINAL_SIZE_ERROR | `received` returns early for `!rs.is_receiving()` | frames for a stream in "Reset Recvd" are dropped unchecked (§4.5 SHOULD) | code violates; a recorded departure (the spec requires §4.5's SHOULDs, `spec.md` §2) |
| Q3 (#2650) | `send_id_error`: STOP_SENDING above the limit is STREAM_LIMIT_ERROR | `insert_remote` returns early | known, open upstream | code violates; known-bug row |
| D16 (new candidate) | `send_id_error`: MAX_STREAM_DATA for an unopened local stream is STREAM_STATE_ERROR | `received_max_stream_data` validates only bidirectional ids; for an unopened local unidirectional stream the send map has no entry and the frame is ignored | RFC 9000 §19.10 MUST | code violates; candidate conformance finding, to witness |
| D8 | `emit(MaxData)`: `max <= window + consumed_total` | `write_control_frames` re-sends `local_max_data` | after a shrink, `local_max_data` is `window + consumed + debt`: a re-sent (lost) MAX_DATA already advertised fails the guard | spec too strict: widen to "or `max <= s.max_data`" (no theorem needs the narrower guard; `max_data` does not change) |
| QW (new candidate) | `emit(MaxData)` after `SetWindow`, and P3 (`max_data <= window_hi + consumed_total`) | `set_receive_window` expanding while `receive_window_shrink_debt > 0` | an expansion adds the whole increase to `local_max_data` without paying the debt, and `Connection::set_receive_window` queues a MAX_DATA. Shrink by d then expand by d raises the credit by d with nothing read. Repeated, the advertised credit grows without bound, past every window the application configured (quinn's tests cover shrink and expand apart, not in sequence) | code violates P3; candidate finding, to witness (Q5): a peer can make the receiver buffer unread data past its configured window |
| QR (new candidate, added 2026-11-05 before instrumenting RESET_STREAM) | `data_error` for a repeated RESET_STREAM: none (the first one set `hw` to the final size, so `grow` is 0) | `received_reset` → `Recv::reset` → `credit_consumed_by(final, data_recvd, local_max_data)`, which runs before the redundancy check | the first reset adds `final - end` to `data_recvd` but leaves `end` as it was, so a retransmitted RESET_STREAM (our ACK lost) is checked for `final - end` new bytes again. When other streams have since used the connection credit (`data_recvd` at `local_max_data`) and the application has not yet read the reset, the duplicate draws FLOW_CONTROL_ERROR and the connection is closed. A legal retransmission by the peer | code violates (Err where the spec does nothing); candidate finding, to witness (Q5) |
| D18 (added 2026-11-05 before instrumenting STREAM) | `frame_apply(Stream)`: no error | `ingest` → `Assembler::insert` → `TooManyChunks` → INTERNAL_ERROR | the reassembly buffer's chunk limit (the fix of GHSA-4w2j: many small gapped frames) closes the connection; the spec models no memory limit | not a defect: a resource-limit departure (premise "the frames fit the reassembly limit", or a spec widening "a receiver may close on resource exhaustion"; decide with D1/D10) |
| D19 (added 2026-11-05 before instrumenting STREAM) | `data_error`: FINAL_SIZE_ERROR for data past a known final size | `ingest`'s first check, `end >= 2^62` → FLOW_CONTROL_ERROR | a frame ending at or past 2^62 on a stream whose final size is known draws FLOW_CONTROL_ERROR, not FINAL_SIZE_ERROR. RFC 9000 §19.8 lets a receiver answer a frame past 2^62 - 1 with FRAME_ENCODING_ERROR or FLOW_CONTROL_ERROR, and the spec leaves the 2^62 wire bound to the coupling (`types.rs`) | the coupling's scope: frames past 2^62 are an encoding matter outside the spec (premise `end < 2^62`, gate category 3a) |
| D20 (added 2026-11-05 before instrumenting emission) | `emit(ResetStream)`: `reset == Some(final_size)`; `emit(StopSending)`: `stopped` | `write_control_frames` pops `pending.reset_stream` and `pending.stop_sending`. It writes RESET_STREAM for any queued id whose send part is still held, and STOP_SENDING for any queued id, even one whose state was discarded | the queues live in `Retransmits`, which the host (`Connection`) owns. The core queues an id only after the step that makes the guard true (`SendStream::reset` after `Reset`, `RecvStream::stop` after `Stop`), and both guards are monotone in the spec. The host re-queues lost frames from `ThinRetransmits`. So the guard holds exactly when the queues hold nothing else | a premise on the host (category 2): the host's queues hold only frames the core queued or wrote. Stated at the emission entry point as `queued_ok(g, pending)`. The core's own pushes satisfy it; carrying it across every entry point (a monotonicity lemma for the spec) is a later strengthening |
| D21 (added 2026-11-05 before instrumenting emission) | `emit(MaxStreams)`: `max <= 2^60` (RFC 9000 §4.6, §19.11) | `write_control_frames` writes `max_remote[dir]`, and `ensure_remote_streams` raises it with no clamp | the invariant bounds `max_remote` only by `allocated + next_remote` (about 2^61). After the peer has opened about 2^60 streams and closed most of them, the internal limit passes 2^60, and the frame breaks a MUST NOT that the peer must answer with FRAME_ENCODING_ERROR | unreachable in practice (2^60 streams); the coupling's scope, as D19: a premise `max_remote <= 2^60` (category 3a), not a finding |
| D14 | `frame_apply(Stream)`: `store` overwrites | the assembler | differs only if the peer changes bytes at an offset | premise (RFC 9000 §2.2), Q3b only |
| Q4, Q5 | `data_error` (FIN below `hw`), the credit check | `ingest`, `credit_consumed_by` | fixed in the port (F-Q4, F-Q5) | these paths verify; on the original code they fail (Q5 shows it) |

Not expected to fail:
- the stream-level credit check (`sent_max_stream_data` is the advertised value);
- the final-size checks;
- the error codes and their order (stream id first, then final size, then credit, as `frame_error`);
- `Open`'s guard (`next < max`);
- `Stop`/`Free`'s consumed accounting (stop credits `end - bytes_read`, which makes `consumed` the extent);
- the emission guards for RESET_STREAM, STOP_SENDING, MAX_STREAM_DATA, MAX_STREAMS;
- STREAM's credit guards (`data_sent <= max_data` and `offset <= s.max_data` are Q2 invariants).

## 7. Plan

| Step | What | Done when |
|---|---|---|
| Q3-1 | `src/protocol/Quic/ghost_log.rs` (`QuicP` on the shared core, as TCP's) | verified |
| Q3-2 | the views (§2–3), the ghost fields, `rel`, `coupled`; `set_params` starts the coupling | `set_params` ensures `coupled` |
| Q3-3 | reception: the six frame handlers, each closing its `Recv` | each verified or failing exactly at a predicted row |
| Q3-4 | the application: open, write, finish, reset, stop, the reads (`Chunks`), the window | as Q3-3 |
| Q3-5 | emission: the control frames, then STREAM's credit and FIN clauses | as Q3-3 |
| Q3-6 (Q3b) | contents: the send buffer's content view (`out`), the assembler's (`data`, `delivered`); STREAM's data clause and the read guards | P6's IOMatch for reads |
| Q3-7 | IOMatch: the frame handed in is the label's; the frames written are the logged ones (through the codec contracts); each application call's arguments and result are its step's | stated in `coupled` and the entry points' contracts |

A predicted failure is not patched around. The obligation is left failing on its path and recorded (premise, spec
widening, or finding), as smoltcp's N4 did. Departures that need a decision are brought to the user.

## 8. Record (predictions against what failed)

### 8.1 Q3-3, part 1 (2026-11-05): MAX_DATA, MAX_STREAMS, MAX_STREAM_DATA

Quinn modules + the Quic spec: 323 verified, 0 errors, no trigger notes.
- **Pattern.**
  - A handler logs its step at entry. The ghost endpoint becomes `recv_post(c, g, f)`: nothing for a frame on a freed
    stream, else the spec's error, else its effect.
  - Every exit must then match the logged endpoint: the code's state reads as it (`rel`), and the code returns an
    error exactly when the spec closed, with the same error.
  - Exits through `?` need no code change.
  - The coupling clause is conditional on `coupled_live()` (no new precondition for the host). A handler called
    outside the coupling (0-RTT's second `set_params`) keeps the ghost fields (`gsame`).
- **Proof structure.**
  - `rel`, `recv_post` and the ghost part of `coupled` (`coupled_ghost`: started, `log_inv`, `replay`) are opaque.
  - Each frame kind has an outcome lemma: the spec's result in the code's terms (`lemma_recv_post_msd`,
    `lemma_max_streams`, `lemma_max_data`).
  - Two lemmas carry the state relation through the code's effects:
    - `lemma_rel_open_remote`: `insert_remote` is the spec's `open_remote`;
    - `lemma_rel_tx_update`: one send slot changes.
  - Helpers whose contracts did not pin their effect now do:
    - `insert_remote`: `remote_opened_by`;
    - `validate_receive_id`: the exact Ok condition and which error;
    - `increase_max_data`, `max_send_data`.
  - `received_max_stream_data` carries `#[verifier::rlimit(30)]` (five exits; it passes at 30, not at 15).
- **D10 confirmed at MAX_STREAM_DATA.** The one failing obligation was "the spec closed ⇒ the code returned an
  error", at the Ok exit. A diagnostic run with the premise assumed verified, which confirms the failure is exactly
  the predicted path: a peer bidirectional stream between the advertised MAX_STREAMS (`sent_max_remote`) and the
  internal limit (`max_remote`). For now the premise is explicit in the contract (`peer_id_ok`); the decision
  (premise, widening or finding) is pending, with D1.
- **D16 withdrawn (a wrong prediction).** `received_max_stream_data` does reject an unopened local stream: its last
  branch, `else if id.initiator() == self.side && self.is_local_unopened(id)`, returns STREAM_STATE_ERROR. The
  prediction was made from a truncated reading of the function.
- **D17 (view, not a failure).** `increase_max_data` raises a send part's credit only while it is `Ready`. The view
  is therefore "the code's credit is at most the spec's" (`send_ok`), which every emission guard needs (`end <=
  peer_credit`).

### 8.2 Q3-3, part 2 (2026-11-05): STOP_SENDING

Quinn modules + the Quic spec: 326 verified, 0 errors, no trigger notes.
- **Host contract** (`stop_sending_checked`): `Connection` rejects a STOP_SENDING for a receive-only stream and for an
  unopened local one, with the errors the spec requires, before it calls `received_stop_sending`. These are its two
  checks, verbatim. The coupling clause assumes them rather than moving them into a wrapper, which would be a new
  function in the port.
- **Premise D10 covers #2650 too.**
  - The one error left to the core is STREAM_LIMIT_ERROR for a peer stream at or above the advertised MAX_STREAMS,
    and the code raises none.
  - Between the advertised and the internal limit, the code opens the streams and marks the send part (D10).
  - At or above the internal limit, it ignores the frame (#2650, known).
  - Both are excluded by the same premise `peer_id_ok`, and the clause is proved under it.
- **Cost.** The first cut exceeded the rlimit. The profile showed `wf`'s send-map quantifiers instantiated thousands
  of times, fed by the open `remote_opened_by` in `insert_remote`'s contract. Making it opaque, and stating
  `lemma_rel_tx_update`'s premise as map equalities instead of a quantifier, brought `received_stop_sending` to the
  default rlimit. `received_max_stream_data` passes at 15 and keeps `rlimit(30)`.
- **Ghost code in an else block.** The exit for a freed send part is the `let ... else { return; }` of
  `get_mut`. A one-line proof block there carries `rel` across `get_mut` (which keeps the map's view, not its
  value; `lemma_rel_views`).

### 8.3 Q3-3, part 3 (2026-11-05): RESET_STREAM; QR confirmed

- **QR confirmed, exactly on its predicted path.** With D10 and D1 as premises, `received_reset` verifies except at
  one exit: `rs.reset(..)?`, where the code returns FLOW_CONTROL_ERROR and the spec does nothing.
  - A diagnostic run assuming the stream is not already in "Reset Recvd" verified, so the failure is the repeated
    RESET_STREAM.
  - A second run, assuming only that the repeated final size passes the code's own credit check, also verified.
  - The obligation therefore fails exactly when the first reset's `final - end` is counted again and the connection
    credit is used up. That is QR as predicted in §6.
- **Masked, one row.** The coupling clause carries `!qr_masked(id, final)`: the stream is in "Reset Recvd" and
  `data_recvd + new_bytes(final) > local_max_data`. It excludes this case and nothing else (the gate taxonomy's 3b:
  a masked finding, one row). QR goes to Q5: witness on the pin and on 0.11.19, then fix and verify.
- **Two steps in one call.** A stopped stream is freed on reset. The handler logs the reception step at entry and the
  spec's `Free` after `stream_recv_freed` (a proof block and two ghost assignments after the call). The IOMatch clause
  is `logged_recv || logged_recv_free`.
- **The relation gained one clause** (`recv_ok`): after a reset the spec's largest offset stays within the final size
  (`hw <= final`). This is a spec invariant (P5) that a repeated RESET_STREAM's proof needs.
- **Contracts made precise**:
  - `Recv::reset`: which error, and the credit bound on success.
  - `insert_remote`: the slot of the id it is called with, kept or new (empty or a recycled part).
- **Cost.**
  - `received_reset` passes at rlimit 60 on its own and carries `rlimit(120)`.
  - The profile puts 50% of the quantifier instantiations in Q2's `wf_send` and `ids_ok` send-map clauses, which this
    handler never touches. They are instantiated once per version of the state.
  - Making `wf_send` opaque outside the send path would remove that cost. That is a refactor of Q2's proofs, left
    for a cleanup pass after Q3.

### 8.4 Q3-3, part 4 (2026-11-05): STREAM; reception complete

- **`received` verifies under its premises.**
  - D10 and D1: the peer stays within the MAX_STREAMS and MAX_DATA we advertised.
  - D5, masked: a frame on a reset stream that the spec rejects.
  - D19: the frame ends below 2^62.
  - D18: the reassembly limit was not hit, stated on the result.
  - Like RESET_STREAM, it logs `Free` after `stream_recv_freed` when a stopped stream reaches its FIN.
- **Every premise is needed, each exactly at its predicted exit.** Diagnostic runs (copies of the tree, not committed)
  dropped one premise each:
  - without D5, the obligation fails at the `!rs.is_receiving()` return (a frame on a reset stream dropped
    unchecked);
  - without D19, it fails at `rs.ingest(..)?` (FLOW_CONTROL_ERROR where the spec, with a known final size, requires
    FINAL_SIZE_ERROR);
  - without D18, it fails at `rs.ingest(..)?` (INTERNAL_ERROR from the reassembly limit, which the spec does not
    have).
- **`Recv::ingest`** states which error it returns (2^62, final size, credit, reassembly limit, in that order), the
  bounds on success, and the final size a FIN sets. The `map_err` closure carries its specification (an annotation).
- **Cost.** `received` passes at rlimit 30 alone and carries `rlimit(60)`.
- **Reception is complete.** All six frame handlers are coupled. Every departure found matches a prediction of §6:
  - D1, D10: tolerance (decision pending);
  - D5: a skipped SHOULD;
  - D18: a resource limit;
  - D19: the wire bound;
  - #2650: known;
  - QR: a new candidate finding.

  One prediction was wrong (D16).

### 8.5 Decisions (user, 2026-11-05)

- **D1, D10: premise and finding.** The spec keeps P1 and P2 against the advertised limits. The coupling clauses
  keep `peer_credit_ok` and `peer_id_ok`, and the departure is finding Q7 (`findings.md`).
- **D18: spec widening.** The spec gains `Error::Internal` (INTERNAL_ERROR, RFC 9000 §20.1) and `Step::Close`: the
  endpoint may close the connection on its own account at any time (§10.2), which only sets `closed` and so leaves
  the invariant and every property intact (`lemma_close`).
  - When `received` returns INTERNAL_ERROR (the reassembly limit), its clause states that the reception stands as
    logged and that `Close` is enabled from the logged state (`close_ok`, `lemma_close_ok`). `Close` is the step the
    host takes when it closes the connection.
  - The D18 premise is gone. `err_v` maps 0x1 to `Internal` and 0x7 to `FrameEncoding`.
- **QR** is finding Q8.
- **D19** stays a scope premise (3a).
- **D5** stays masked (3b, a skipped SHOULD).

### 8.6 Q3-4 (2026-11-05): open, write, finish, reset, stop, the reset query, the window

No departure; no prediction covered these calls.

- **`Streams::open`** logs `Open` after `insert_local`. Its result is the stream the spec opens: initiator,
  directionality, and index `local_opened`. The two early returns change nothing in the view, because
  `streams_blocked` is not in it.
- **`SendStream::finish`** logs `Finish` on success and nothing on an error.
  - The code refuses to finish a stopped stream. The spec's `Finish` would allow it, so the code is stricter.
- **`SendStream::reset`** logs `Reset` with the bytes written as the final size, and nothing on a repeated reset.
  - The spec's guard needs the final size to cover what was sent and to lie within the stream credit and the
    connection credit. It holds because the code counts bytes written against MAX_DATA (`data_sent`), and nothing
    past them is ever sent.
  - That last fact is now part of the view for a freed send slot: `tx_view_ok`'s `None` arm went from `true` to
    `sent_hw <= out.len()`. `lemma_sent_le_out` sums it over all send parts.
- **Contract changes (annotations, no logic):**
  - The `get_or_insert_with` closures that create a send part state `Send::new`'s full result (credit, empty
    buffer, no STOP_SENDING), so a new part reads as `fresh_tx`.
  - `Send::finish` states that it moves to `DataSent`.
  - `Send::finish` and `Send::reset` keep `stop_reason`.
- **A `?` exit cannot carry ghost code.** Before the `?`, the handles therefore prove that every state with the same
  views is coupled (`lemma_live_same_forall`, `lemma_live_tx_forall`).

Quinn modules + Quic spec: 351 verified, 0 errors.

Part 2 adds the rest of the calls:

- **`SendStream::write`, `write_chunks`** (through `write_source`) log `Write` with the bytes the send buffer took.
  Errors log nothing: the blocked exits change only fields outside the view (`lemma_live_tx_view_forall`).
  - The bytes come from a content view of the send buffer, `spec_data()`: the unacknowledged segments, concatenated
    (`seg_bytes`). `Send::write` states that its old content is a prefix of the new one, and that the content grew
    by the bytes written. The `Write` bytes are that suffix.
  - This is the first piece of Q3b, the send side's content view, taken early because `Write` must name its bytes.
    `send_ok` still ties only `out.len()`. The clause "the segments hold `out[base..]`" comes with emission and
    acknowledgement (Q3-5, Q3b).
  - A ghost field holding the bytes written was not possible. `Ghost` implements neither `Debug` nor `Default`,
    which `Send` and `SendBuffer` derive. The segments already hold the bytes, so no field is needed.
- **`RecvStream::stop`** logs `Stop`. When the final size is known, it also logs `Free`, because the code then
  disposes of the state at once.
  - The credit `Recv::stop` returns (the unread bytes, or 0 after a reset) is exactly what `Stop` adds to the
    consumed bytes (`lemma_stop_part`).
  - The `Free` guard (everything up to the final size consumed) follows: the spec's consumed bytes never pass
    `extent` (`lemma_stop_steps`).
- **`RecvStream::received_reset`**, the handle's query, logs `Free` when it reports a reset. The code disposes of
  the state at that point, and the spec's guard holds: a reset part's consumed bytes are its final size. §4 listed
  this call as closing nothing; that row is corrected.
- **`set_receive_window`** logs `SetWindow`. The credit clause of `rel` survives both branches:
  - growing raises the internal limit by at most the growth;
  - shrinking adds the difference to the debt (saturating, which only lowers the bound needed).
- **Contract changes (annotations, no logic):**
  - `Recv::stop` states that an error leaves the part unchanged.
  - `Send::write` states that a successful write found the stream `Ready`.
  - `SendBuffer::write` states that the content grew by the chunk.
- **rlimit:** `stop` and `write_source` carry `#[verifier::rlimit(30)]`. The cost is the state invariant over
  several versions of the state, as in §8.3.

Quinn modules + Quic spec: 365 verified, 0 errors, no trigger notes.

Part 3, the calls that take no step: `Streams::accept`, `SendStream::set_priority`, `StreamsState::poll`,
`set_max_concurrent` and `set_send_window` state that the coupling survives with the ghost state unchanged.
- **What they change is outside the view:** the reported count, the priority (on a send part that may be created
  fresh), events, the `opened` flags and the blocked list, the internal stream limit, the send window.
- **`queue_max_stream_id`** already states that the state is unchanged.
- **The loop in `poll`** pops the blocked list in its header. Its invariant therefore names the state at the loop head
  (`pre`), and it has to restate `live`'s definition, because a Verus loop body keeps only its invariant.
- **Still open:** `reset_acked`, `received_ack_of` and `retransmit` change sent data and acknowledgements, so they
  come with emission (Q3-5).

Quinn modules + Quic spec: 365 verified, 0 errors, no trigger notes.

### 8.7 Q3-5, part 1 (2026-11-05): the control frames; D8, D20, D21, QW

`write_control_frames` logs one `Emit` for each RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS
it writes. The blocked frames (STREAMS_BLOCKED, DATA_BLOCKED, STREAM_DATA_BLOCKED) take no step, as §3 says. Its
clause states that the coupling survives and that the log grew by `Emit` records (`logged_emits`). That the records
are the frames in `buf` is IOMatch, Q3-7.

Instrumenting failed at exactly the two predicted sites, MAX_DATA and MAX_STREAMS; every other section verified.

- **D20 (the queues): a premise, as predicted.** The clause is conditional on `queues_ok(pending)`: every queued
  RESET_STREAM's stream is reset in the spec, every queued STOP_SENDING's stream is stopped. The core's own pushes
  (`SendStream::reset`, `RecvStream::stop`) come after those steps. The host's re-queue of lost frames is the
  category-2 contract.
- **D21 (MAX_STREAMS past 2^60): a premise, as predicted.** The emission fails only on the count bound. A
  diagnostic run assuming `max_remote <= 2^60` verified. The clause carries `stream_counts_ok` (category 3a).
- **D8 (MAX_DATA): a spec widening, decided by the user.** The emission fails only when a shrink debt is outstanding.
  A diagnostic run assuming no debt verified. Three cases have a debt:
  1. a lost MAX_DATA re-sent after a shrink (the predicted D8);
  2. credit computed under the old window, not yet announced, announced after a shrink;
  3. QW.

  The predicted widening ("or at most the value already advertised") covers only case 1. The user chose the
  widening to the largest window configured: `emit(MaxData)` now requires `max <= window_hi + consumed_total`, P3's
  own bound (`spec.md`).
  - `rel` gains `receive_window + shrink debt <= window_hi`. With it, the emission verifies in cases 1 and 2.
  - A shrink keeps the sum; a read pays the debt (`lemma_rel_rx_update` now requires the debt not to grow); the base
    case has no debt.
- **QW (case 3): finding Q9, decided by the user.** The new clause of `rel` fails at exactly one place:
  `set_receive_window`'s growing branch, with a debt outstanding, when the new window plus the debt passes
  `window_hi`. That is the predicted site. The clause carries `!qw_masked` (category 3b). Q5 witnesses it and fixes
  it in the port (the growth pays the debt first).
- **The proof.**
  - MAX_STREAM_DATA re-reads the receive part (`lemma_rel_rx_held`) and updates its credit.
  - RESET_STREAM reads the final size from the held send part (`lemma_emit_reset`).
  - MAX_DATA and MAX_STREAMS update the advertised limits (`lemma_rel_max_data_sent`, `lemma_rel_max_streams_sent`).
  - The RESET_STREAM loop states that the send map's view is unchanged as its own clause, as `poll` does (§8.6,
    part 3).
- **A trusted specification:** `VarInt`'s derived order compares the integers it holds (`PartialOrdSpecImpl`,
  `support_specs.rs`). Without it, `max > self.sent_max_data` has no meaning for the solver, and the advertised
  limit after a MAX_DATA (the larger of the two) cannot be stated. `port-audit.md` §4.18.

Quinn modules + Quic spec: 369 verified, 0 errors, no trigger notes.

### 8.8 Q3-5, part 2 (2026-11-05): STREAM frames

`write_stream_frames` logs one `Emit(Stream)` per STREAM frame. No departure, as §6 expected: the credit guards are
Q2 invariants.
- **What the record covers.** The frame's data is the spec's bytes at its offsets (`stream_frame`). That `buf`
  holds the same bytes is the content clause of Q3b, as §7 plans. This part closes the frame's other guards:
  - the stream is not reset;
  - the range lies in what was written;
  - FIN only at the end of a finished stream;
  - the stream credit: what was written lies within the peer's MAX_STREAM_DATA;
  - the connection credit: the bytes sent are at most the bytes written, `data_sent`, which lies within the peer's
    MAX_DATA (`lemma_emit_stream`).
- **The largest offset sent.** The spec's `sent_hw` becomes the larger of itself and the range's end. In the code,
  `poll_transmit` advances `unsent` only for new data. A retransmitted range must therefore lie below `unsent`.
  - The host's contract on `retransmit` already says so: a lost range was sent.
  - The view (`send_ok`) now carries it as a clause: what is queued for retransmission lies below `unsent`.
  - It is not in `SendBuffer::wf`, because 0-RTT's `retransmit_all_for_0rtt` resets `unsent` to 0. 0-RTT is outside
    the coupling.
  - Supporting contracts (annotations): `poll_transmit` and `retransmit` state how the queue changes, and the first
    states the new `unsent`. `Send::new`, `Send::reset` and the six closures that create a send part state that the
    queue is empty.
- **rlimit:** `write_stream_frames` carries `#[verifier::rlimit(30)]`.

Quinn modules + Quic spec: 370 verified, 0 errors, no trigger notes.

Part 3, acknowledgement and retransmission. `received_ack_of`, `retransmit` and `reset_acked` take no step and keep
the coupling, as §4 says.
- **The spec keeps every send part.** A part the code frees reads as `sent_hw <= out.len()`. This covers a fully
  acknowledged finished stream and an acknowledged reset. `lemma_rel_tx_update` now also covers a removed slot.
- **An acknowledgement** moves only what the view leaves out: the acknowledged prefix and `finish_acked`.
  `Send::ack` now also states that it keeps `stop_reason`.
- **A retransmission** queues a range below `unsent`, by the host's contract `lost_ok`, so the clause of part 2
  holds.

This completes Q3-5: every entry point that writes frames or takes acknowledgements is coupled.

Quinn modules + Quic spec: 370 verified, 0 errors, no trigger notes.

### 8.9 Q3-6, part 1 (2026-11-06): the send side's content

The view of a send part (`send_ok`) now ties its content, not only its length. The bytes the buffer holds
(`SendBuffer::spec_data`, the unacknowledged segments concatenated) are the spec's `out` from the first
unacknowledged offset on: `out[base..] == spec_data`. Every entry point keeps the clause:
- a write appends the bytes taken (§8.6);
- an acknowledgement trims the front. `SendBuffer::ack` proves it through both of its loops: whole segments popped
  (`lemma_seg_bytes_drop_first`) and the first one advanced (`lemma_seg_bytes_front`);
- a reset discards everything and moves the base to the end;
- emission and retransmission leave the segments as they are;
- a new part holds nothing at base 0 (`fresh_part`, `lemma_slot_part`).

`SendBuffer::get`, trusted (QT4), now also states that the slice it returns holds the buffer's bytes at those
offsets. With this clause, the bytes `write_stream_frames` copies into `buf` are the spec's `out` at the frame's
offsets, which is the frame's data in its `Emit` record. Stating that about `buf` is IOMatch (Q3-7).

One pitfall cost two runs: `forall|y| P(y) && Q && R` quantifies `Q` and `R` too. They hold, but they are out of
reach without an instantiation. Every such conjunct is now parenthesized.

Quinn modules + Quic spec: 374 verified, 0 errors, no trigger notes.

### 8.10 Q3-6, part 2: the receive side (plan and predictions, 2026-11-06, before instrumenting)

The receive part's view (`recv_ok`) gains the assembler's content and the delivered offsets, in three steps.
- **A. Content.** `asm_holds(a, data)`: every buffered byte is `data` at its offset. `insert`, `read`, `defragment`
  (a merged buffer is its pieces concatenated), `ensure_ordering` and `clear` keep it. `read` returns bytes that
  are `data` at their offsets.
- **B. Delivered offsets.**
  - Ordered mode: `read == bytes_read`, and every delivered offset lies below it.
  - Unordered mode: the buffers are pairwise disjoint and disjoint from `delivered`, and both lie in `recvd`. This
    strengthens the counting invariant of Q2 (`bytes_read + buffered <= |recvd|`). A frame adds only gaps of
    `recvd`, so it adds nothing delivered or buffered again (P6, each byte once).
- **C. The reads.** `Chunks::next` logs `Read` (ordered) or `ReadAny` (unordered); `finalize` logs `Free` when it
  disposes of the state. While a `Chunks` holds the receive part out of the map, `rel` reads it from the `Chunks`.
  The credit the reads have not yet returned is §2.1's `pending_reads`.

Predictions:
- **D14:** a premise at STREAM reception: the peer's bytes at an offset never change (RFC 9000 §2.2). The spec's
  `store` keeps the last copy; the code keeps the first (unordered) or both (ordered).
- **Read and ReadAny:** their guards hold given A and B. No other departure is expected. Stop and reset clear the
  assembler, and reads on a reset or stopped stream return an error, which takes no step.

### 8.11 Q3-6, part 2 (2026-11-06): the receive side's content and delivered offsets (A and B)

The view of a receive part (`recv_ok`) now ties its contents. For a stream still receiving and not stopped, the
assembler satisfies `asm_dview(r.data, r.delivered)`, and an ordered stream's read index is the spec's `read`.
- **A, content.** `asm_holds(a, m)` holds when every byte buffered is `m`'s at its offset.
  - The assembler cannot carry a ghost field, because it derives `Debug` and `Default`. Its functions therefore take
    the spec's map as an erased argument (`Ghost(m)`).
  - `defragment` keeps every byte at its offset. A trimmed buffer keeps the bytes past its prefix, and a merged run
    is its pieces concatenated.
  - `read` returns `m`'s bytes, and what stays buffered still holds `m`.
  - `insert`, given D14, leaves the buffers holding `store(m, frame)`.
- **B, delivered offsets.** `asm_dview(a, m, d)` adds the delivered offsets `d`. In ordered mode, `d` lies below the
  read index. In unordered mode:
  - the buffers lie pairwise apart, inside what was received and not delivered;
  - `d` itself lies inside what was received.

  The proofs:
  - "Inside what was received and not delivered" is stated as holding `m` restricted to that set. So `defragment`'s
    content proof also shows that merging keeps the buffers inside it, with no separate proof of coverage.
  - `read` marks the chunk delivered. The chunk was not delivered before (in ordered mode, it starts at the read
    index), and the other buffers lie apart from it.
  - `insert` in unordered mode cuts the frame at the gaps of `recvd`. Each piece lies outside `recvd`, so it is
    outside `d` and apart from every buffer: the existing ones are inside `recvd`, and earlier pieces lie below the
    cut point. This is P6's "each byte once" at the code level.
  - `ensure_ordering` switches modes after `defragment`, with every buffer past the read index.
- **D14, confirmed as predicted.** `received` carries the premise `peer_bytes_ok`: the frame agrees with the bytes
  its stream already received. A diagnostic run without it (not committed) fails at exactly one place: the content
  clause after `ingest`, on the return for a stream still receiving.
- **Other changes.**
  - `Recv::fresh` now states an empty assembler.
  - `lemma_fresh_recv` gives the content view of a new part.
  - `received_stop_sending` carries `#[verifier::rlimit(30)]`, because `rel` grew with the content clause.

Next, C: the reads (`Chunks`).

Quinn modules + Quic spec: 393 verified, 0 errors, no trigger notes.

### 8.12 Q3-6, part 3 (2026-11-06): the reads (C); Q3-6 complete

A read in progress (`Chunks`) holds the stream's receive part out of the map. It returns the connection credit for
the bytes it read only when it is finalized. Its coupling (`Chunks::coupled_live`) is therefore stated of a view
that undoes both:
- the log as `StreamsState::coupled_live` has it, and the stream exists in the spec;
- while readable, `rel` of the state with the part back in the map and the credit plus the bytes read;
- once the state is disposed of, `rel` of the state with the credit plus the bytes read;
- once finalized, the state's own `rel`.

`rel` became `rel_v(s, receive map, credit, g, c)` for this (§8.11 follow-up, fcbb93d1). The state's own `rel` is
`rel_v` of its own map and credit.

- **`Chunks::new` (through `RecvStream::read`)** takes no step. The part handed out reads as before, whether the
  stream's order switched or not.
- **`Chunks::next`.**
  - A chunk read logs `Read` (ordered) or `ReadAny` (unordered). The guards come from the assembler: the chunk's
    bytes are the spec's received bytes, it was not delivered, and in ordered mode it starts at the spec's `read`.
  - A non-empty chunk means the stream was not reset.
  - Disposing of the state logs `Free` (`lemma_free_logged`). That happens when the stream was read to its final
    size, or when it was reset; the consumed bytes are then the extent.
  - `Blocked` takes no step. The part still reads as the spec's, though the ordered read may have dropped stale
    buffers.
- **`finalize_inner`** puts the part back and returns the credit (`lemma_rel_v_credit`). The credit clause holds
  because the reads already raised `consumed_total` by the bytes they read.

No departure; no prediction covered the reads beyond D14.

This completes Q3-6, and with it every entry point of the stream core except 0-RTT (out of scope, §5):
- reception;
- the application calls, including the reads;
- emission;
- acknowledgement and retransmission.

What remains is Q3-7, IOMatch.

Quinn modules + Quic spec: 398 verified, 0 errors, no trigger notes.

### 8.13 Q3-7, part 1 (2026-11-06): IOMatch for the application's data

Gate green at 4227907f (Q3-6 complete): 9,122 verified, 0 errors (logs in the scratchpad, `q36-4227907f`).

The application calls already matched their steps' ids and arguments (open, finish, reset, stop, the window). The
data now matches too:
- **Reads.** `Chunks::next` states that a chunk's bytes are the bytes the spec received at the chunk's offsets
  (`read_matches`). These are the offsets its `Read` or `ReadAny` step marks delivered.
- **Writes.** `write(data)` states that the `Write` step's bytes are the first `n` bytes of `data`.
  `write_chunks(data)` states the same for the chunks, concatenated.
  - The byte sources (`ByteSlice`, `BytesArray`) were already trusted for `pop_chunk`, as host-side support (Q2).
    They now also state that a chunk is the source's next bytes (`rest()`), and their constructors state where
    `rest()` starts.
  - `Send::write` carries this through its loop: the bytes the buffer took are the source's first `w.bytes`.

Next: emission, through the codec contracts (§7). The bytes `write_control_frames` and `write_stream_frames`
append to `buf` should be the encodings of the frames their `Emit` records log.

Quinn modules + Quic spec: 398 verified, 0 errors, no trigger notes.

### 8.14 Q3-7, part 2 (2026-11-06): IOMatch for emission; Q3 complete

`write_control_frames` and `write_stream_frames` now state what they write. The log grew by `Emit` records that
consume nothing, and the bytes appended to `buf` begin with the encodings of the records' frames, in order
(`logged_emits_io`).
- **The frame-to-bytes relation.** `wire_of(f, w)` says that `w` is the codec's encoding of a frame the code built
  whose spec view is `f`. By frame:
  - RESET_STREAM and STOP_SENDING: the frame encoders' bytes, for a frame with that id (and, for RESET_STREAM,
    that final size);
  - MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS: the frame type's number and the values, each as a `VarInt`;
  - STREAM: the header the encoder writes for a frame with that id, offsets and FIN, followed by the frame's data.
- **What follows the logged frames.** In `write_control_frames`, the blocked frames (STREAMS_BLOCKED, DATA_BLOCKED,
  STREAM_DATA_BLOCKED) come after them. They take no step, so the clause states a prefix. In `write_stream_frames`
  the buffer gains exactly the frames' bytes.
- **STREAM data.** `get` returns the bytes the send buffer holds at the requested offsets, which are the spec's
  `out` there (§8.9). The copy loop appends them after the header, so a frame's data in `buf` is its `Emit` record's
  data.
- **Trusted codec contracts.** The codec was already trusted support (Q2, `port-audit.md` §4.18). Its contracts now
  also state its output:
  - `BufMut::put_slice` appends (`bytes()`, a `Vec`'s view);
  - `Codec::encode` appends the value's encoding: a `VarInt` or stream id as `var_enc` of its value, a frame type as
    `var_enc` of its number;
  - `BufMutExt::write` and `write_var` append the same;
  - the frame encoders append `meta_enc`, `reset_enc` and `stop_enc`, left uninterpreted.

  The frame-type constants state their numbers.

With this, Q3 is complete. Every entry point but 0-RTT refines the spec's steps through the ghost log:
- reception;
- the application calls, including the reads;
- emission;
- acknowledgement and retransmission.

Each entry point's contract states its IOMatch: the frame handed in, the application's arguments, data and results,
and the bytes written.

Premises: D1 and D10 (finding Q7), D5 masked, D14, D19, D20, D21, QR (finding Q8) masked, QW (finding Q9) masked.
Spec widenings: D18 (`Close`) and D8 (`window_hi`).

Quinn modules + Quic spec: 403 verified, 0 errors, no trigger notes.

### 8.15 Q4b (2026-11-06): premise D14 discharged for a peer that follows the spec

D14 (`peer_bytes_ok`, §8.11) is a premise about the peer: a STREAM frame never changes the bytes at an offset already
received (RFC 9000 §2.2, a MUST NOT). The two-endpoint model of P6 (`spec.md` §4) proves this premise for every STREAM
frame that a peer following the spec emits (`theorem_d14`, `delivery.rs`). The theorem's conclusion is the premise's
body: `bytes_agree` moved from the port's `assembler.rs` to the spec's `bytes.rs`, and the port re-exports it.

The proof is P6's frame and receiver invariants plus one more, `ids_ok`. A frame names a stream its sender has, so a
peer never names one of our streams that we have not opened. A frame for a stream we have stored bytes for therefore
agrees with them. A frame for a peer stream that the frame itself opens meets an empty part.

D14 stays a premise of `received`, in category 2 (the peer's contract). A peer that violates it breaks RFC 9000. A peer
that follows the spec cannot violate it.

Quinn modules + Quic spec: 447 verified, 0 errors, no trigger notes.

### 8.16 Q5 (2026-11-06): findings Q8 and Q9 fixed; their masks removed

The two masked rows are gone. Fix F-Q8 makes `Recv::reset` return on a repeated RESET_STREAM before the credit check.
Fix F-Q9 makes the window's growth pay the shrink debt first (`port-audit.md`, Q5 fixes). With both, `received_reset`
and `set_receive_window` refine their spec steps with no mask, as predicted (`findings.md`). The masked rows of §8.3
(QR) and §8.7 (QW) are history.

Premises now:
- D1 and D10 (finding Q7, a premise by decision);
- D5, masked;
- D14 (a premise of the port, proved for a peer that follows the spec, §8.15);
- D19, D20, D21.

## 9. StateMatch in the one format: inventory and plan (phase 0, 2026-11-21)

The format is `theory/contract-framework.md` §8.4; OpenRaft, raft-rs and smoltcp are in it. quinn's StateMatch today
is a relation, not an equation, behind a ghost mirror of the replay:

```text
coupled  :=  coupled_ghost(gon, g0, c, glog, g)                 // started; log_inv; g == replay(g0, glog)
             && (g.closed is None ==> rel(self, g, c))          // the code's fields read as g (couple.rs, opaque rel_v)
             && io_rec(..)                                      // IOMatch, not StateMatch
```

Measured at `main` `269e33b6`.

### 9.1 What stands between quinn and the format

1. *The mirror `g`* (`StreamsState.g`, the one MIRROR field of §8.3's census). 195 reads, 23 ghost writes, in three
   files. Target: an accessor `g()` that is `replay(glog.start(), glog@)`.
2. *A relation per part, not an equation.* `rel_v` compares six connection fields by equality, three by inequality,
   and each stream part through `rx_view_ok` / `tx_view_ok`, which are relations over a slot of the code's maps.
3. *Nested state.* `Endpoint` has 14 fields; six of them are sequences of `Rx` (10 fields) or `Tx` (6 fields). A
   source is per sub-field, and per slot state (`Free`, live, freed).
4. *Only while open.* `rel` holds while `g.closed is None`. After a stream-layer error the code's state is not
   compared at all.
5. *A state the node does not hold.* `rel_v` takes the receive map and the connection credit as arguments: a read
   in progress has its receive part out of the map and its credit not yet returned (`recv.rs`, four uses). This is
   §8.4's rule 5 on the code's side.

### 9.2 The fields

`Endpoint`:

| Field | Target source | What `rel_v` says today | Relation |
|---|---|---|---|
| `me` | code: `side_v(side)` | equal | eq |
| `local_limit`, `remote_limit` | code: `max`, `sent_max_remote` | equal | eq |
| `max_data`, `peer_max_data`, `window` | code: `sent_max_data`, `max_data`, `receive_window` | equal | eq |
| `window_hi` | replay | `receive_window + shrink_debt <= window_hi` | le |
| `closed` | replay | none (it is the condition of the rest) | `true` |
| `rx_lb`, `rx_rb`, `rx_ru` | mixed, per sub-field (below) | length is `next` / `next_remote`; each part `rx_view_ok`; `data_recvd == recv_total`; `local_max_data <= window + consumed_total + debt` | eq (length); eq, le (sums) |
| `tx_lb`, `tx_lu`, `tx_rb` | mixed, per sub-field (below) | length; each part `tx_view_ok`; `data_sent == out_total` | eq (length); eq (sum) |

`Rx`, for a live receive part (`recv_ok`). A `Free` slot is `fresh_rx(w)`, all code. A freed slot (`None`) has
`freed` from the code and every other field from the replay, with no clause.

| Sub-field | Target source | Clause | Relation |
|---|---|---|---|
| `freed`, `stopped`, `credit`, `reset`, `final_size`, `consumed` | code | equal | eq |
| `hw` | code (`end`) until a reset; replay after | after a reset: `hw <= final_size` | bound |
| `read` | code while live, unstopped and ordered; replay otherwise | — | — |
| `data`, `delivered` | replay | `asm_dview`: the assembler holds the received bytes apart from the delivered ones (live, unstopped) | window-eq |

`Tx`, for a live send part (`send_ok`). A fresh slot is `fresh_tx(c)`. A freed slot: all replay, with
`sent_hw <= |out|`.

| Sub-field | Target source | Clause | Relation |
|---|---|---|---|
| `stop_rcvd` | code | equal | eq |
| `out` | replay | its length is the buffer's offset; from the first unacknowledged offset on it is the buffer's data | eq (length); window-eq |
| `peer_credit` | replay | the code's `max_data` is at most it (raised only while `Ready`) | le |
| `reset` | code and `out`: `Some(|out|)` when `ResetSent` | equal | eq |
| `fin`, `sent_hw` | code unless `ResetSent` (then `sent_hw == |out|`, `fin` free) | equal | eq |

Clauses of the code alone (no replay field; they go to a `code_inv`, as in smoltcp): `config_ok` (the K constants
against the configuration), `free_ok`, and `send_ok`'s "what is queued for retransmission was sent".

### 9.3 Differences from the format, to decide

- *Sources per sub-field and per slot state.* The source mark is on `Rx`'s and `Tx`'s fields, inside two view
  functions (`rx_view(slot, r)`, `tx_view(slot, t)`), not on `Endpoint`'s six sequences. The lint needs a nested
  mode, or reads the three structs as three tables.
- *Only while open.* Either the top level is `g().closed is None ==> view == g()`, a condition before the equation,
  or the view returns the replay whole once closed. The first says what is true; the second keeps one equation.
- *Sums.* `data_recvd == recv_total(g)` ties a code counter to a sum over every receive part, replay sub-fields
  included. It is a tie of the sequences, not of one sub-field.

### 9.4 Plan

- *1, the mirror.* `g` becomes `g()`, its writes go (as OpenRaft's 1b, one field). `coupled_ghost` loses
  `g == replay(..)`.
- *2, the view and the ties, beside `rel`.* `ep_view(s, recv, r)`, `rx_view`, `tx_view`; `replay_fields_inv(s,
  recv, local, r)` with one tie per replay or mixed field; `code_inv(s)`. A lemma proves
  `rel_v(s, recv, local, g, c) <==> (ep_view(s, recv, g) == g && replay_fields_inv(s, recv, local, g) && code_inv(s, c))`.
- *3, the definition.* `coupled_open` states the new form. Two ways for the proofs:
  - (a) they keep `rel` as their working form and cross by the lemma of step 2. `rel` stays, proved equivalent;
    a reviewer reads `ep_view` and `replay_fields_inv` only. About two days.
  - (b) `rel`, `rx_view_ok`, `tx_view_ok` and their lemmas are rewritten over the view and the ties, and deleted
    (what smoltcp did, on a flat state of 16 fields). 54 uses of `rel`, 28 reveals of `rel_v`, 54 uses of the two slot
    relations. About a week.
- *4.* The lint's nested mode, the field tables into §2, three negative controls, the gate.

### 9.5 Record

**Step 1, the mirror (2026-11-21).** `StreamsState.g` is gone: `g()` is `replay(glog.start(), glog@)`. 188 reads
renamed, 23 ghost writes and 10 frame clauses removed. The writes were all `g = if live { post } else { g }` right
after the step's log append, so no proof read the field between the two. Quinn modules and the Quic spec: 478
verified, 0 errors, at the first run. The ghost-field census has no MIRROR field for quinn any more.

**Step 2, the view and the ties (2026-11-21).** In `couple.rs`, beside `rel`: `rx_view`, `tx_view` and `ep_view`, with
a mark on every field; `tie_rx` and `tie_tx` for a live part; eight ties of the endpoint and `replay_fields_inv`;
`code_tx` and `code_inv`; `state_match`. `lemma_rx_format` and `lemma_tx_format` prove a slot's relation equal to its
view and its tie (and, for a send slot, `code_tx`); both go through with no hint. `lemma_rel_format` proves
`rel_v <==> state_match`.

**Step 3, the definition (2026-11-22).** `coupled_open` states `g().closed is None ==> state_match(..)` (§2.0); the
proofs keep `rel` (way (a) of §9.4, the user's choice). What it took:
- `state_match` is opaque, as `rel_v` is. Open, its unfolding put the whole view in every context that opens
  `coupled`, and `received_max_stream_data` ran out of rlimit.
- `lemma_rel_format` cannot be a module-level `broadcast use` in `state.rs` or `recv.rs`. It reads `peer_of`
  (`state.rs`) and `spec_final` (`recv.rs`), and Verus rejects the cycle. It is a `broadcast use` inside the ten
  functions of `state.rs` that open or build `coupled` themselves (`set_params`, the five `received_*` handlers
  that failed without it, the four `lemma_live_*_forall`), and a plain call in `lemma_coupled_parts`,
  `lemma_coupled_intro` and `lemma_log_recv`.
- The `forall` lemmas' helpers trigger on `rel(s2, ..)`, a term the format's unfolding does not produce. Each lemma
  ends with an `assert forall .. by { assert(couple::rel(s2, ..)); }`.

No other proof changed. Quinn modules and the Quic spec: 481 verified, 0 errors (478 before, plus the three lemmas of
step 2).

**Step 4, the lint, the tables, the controls (2026-11-22).** `scripts/statematch_lint.py` has three quinn rows and a
nested mode (§2.0; contract-framework §8.4, "What quinn added"). It rejects the five mutants tried on it: a mark
removed (`stop_rcvd`), a record tie's item removed (`read`), a `[code]` field reading the replay (`peer_max_data`,
`Rx.credit`), a tie left out of `replay_fields_inv` (`tie_window_hi`).

Negative controls (each mutant of `couple.rs`, all quinn modules and the Quic spec verified):

| Mutant | Result | Where it fails |
|---|---|---|
| A `[code]` field of the view reads the wrong value: `peer_max_data: s.max_data + 1` | 1 error | `lemma_rel_format`, both directions (`v == g` from `rel_v`; `rel_v` from the format) |
| A tie's inequality reversed: `tie_window_hi` with `>=` | 1 error | `lemma_rel_format`, both directions |
| A clause of a tie replaced by `true`: `tie_tx_lb`'s `data_sent == out_total(r)` | 1 error | `lemma_rel_format`, the format to `rel_v` |

They fail at the lemma and nowhere else. That is way (a): the proofs read `rel`, and the lemma is what binds the
format to it. A weakened tie is still implied by `rel`, so only the direction back to `rel` breaks.

**Gate (2026-11-22).** On `77951c33` (this branch with `origin/main` `f35f157a` merged in), clean and pushed:
format, lint, test, rolling, mako, drift all pass; rolling 10,436 verified, 0 errors; 0 trigger notes. Logs in
`~/gate-logs/quinn-statematch-77951c33`. Not merged into `main`.

## 10. Q10: the channels other than frames (2026-11-29, the user; raft-rs A26's kinds, `theory/contract-framework.md` §8.8)

The stream layer has no storage. Besides frames, what crosses its boundary is the application (bytes written and
read, the calls that open, finish, reset and stop a stream), the host's reports and configuration, and the queries.
The survey of 2026-11-28 found the application's calls already steps of the log with their bytes stated
(`logged_app`, `logged_read`, `read_matches`). This step adds the queries that have a reading in the replay. No
executable line changed.

**Queries, as projections of the replay** (each under `coupled_live`, stated as the clause's premise):

| Query | Its result, in the replay's terms |
|---|---|
| `Streams::accept` | the id handed to the application has the direction asked for and an index below `peer_opened(dir)`: a stream the peer opened (`rx_rb` / `rx_ru` of the replay) |
| `Streams::remote_open_streams` | at most `peer_opened(dir)` |
| `StreamsState::write_limit` | at most `conn_credit_left()`: the peer's MAX_DATA less the bytes written on all streams (`peer_max_data - out_total`) |

`peer_opened` and `conn_credit_left` are two small spec functions over `g()`, the replay; `lemma_queries` reads them
off the code through the relation's counters (`couple::lemma_rel_counters`).

**Excluded, with the reason.**
- Stream events (`poll`): the `opened` flags, the event queue and the blocked list are not in the view (§2.4), and no
  invariant ties them to the log; `Readable` and `Writable` are hints with no meaning in the specification. Tying
  `Opened`, `Finished` and `Stopped` needs new invariant clauses over the queue: left for a later step.
- `SendStream::stopped`, `priority`, `received_reset`'s code: a handle's id is the host's (finding Q6), so nothing says
  the stream is one the replay has opened; the error codes are not quantities of the specification.
- The host's reports of acknowledgement and loss (`received_ack_of`, `retransmit`, `reset_acked`): trusted premises
  (`ack_ok`, `lost_ok`, roadmap §2). Stating them over the send record needs the history of ranges sent and
  acknowledged, which the view leaves out.
- Configuration (`set_params`, the window setters), the transmit hints, `Retransmits`, the frame statistics:
  scheduling and configuration, no state of the specification.
- Direct access: `StreamsState` has no `pub` field; the reference into it (`Streams::state`) is compiled for fuzzing
  only.

**Verified.** The 29 quinn and QUIC modules: 482 verified, 0 errors. Controls, each a stronger claim in place of a
statement, the function re-verified alone, each rejected at that postcondition: `accept` with the index one further
below; `remote_open_streams` strictly below; `write_limit` strictly below the credit left.

**Gate.** Green on `8b7f91ec`, six jobs: 10,626 verified, 0 errors, 0 trigger notes; the audit surfaces match; step
contracts no new gap; harness 671 lines identical; tests 2,733/0; Mako and drift pass. Logs:
`~/gate-logs/quinn-channels-8b7f91ec`.
