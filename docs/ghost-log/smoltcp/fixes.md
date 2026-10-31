# smoltcp: the fixes, proved (branch `smoltcp-fixes`)

> Started 2026-10-31 at the user's request: report the findings that are still open upstream, each with a fix
> that removes the finding's premise and still passes verification. The branch starts from `main` `b8ebe113`.
> On this branch the port is no longer upstream's code: each fix changes the code on purpose, unlike the port's
> own changes (`port-audit.md`), which change no logic.

## 0. Status (2026-10-31)

Five findings are fixed and proved: TCP-02, TCP-10, TCP-11, TCP-13 and TCP-14. These are the five that are
still open on upstream `master` (`24bda3b4`), as the witnesses re-run there show (`findings.md` §4).

For each fix:
- the port's code changed;
- the premise that had excluded the finding is gone;
- the socket module verifies with the default Verus of the gate (1018): 228 verified, 0 errors, no
  automatically chosen triggers. On `main` it is 221.

The same fixes, written against upstream `master`, are in [upstream-patches/](upstream-patches/), one file per
finding. With each patch applied on its own, upstream's `cargo test --lib` passes (681 tests), and the
finding's witness no longer shows the behaviour.

Not fixed here:
- TCP-05 and TCP-09: reported upstream by a third party (#1227, #1228), so not ours to fix first.
- TCP-06 and TCP-12: fixed upstream (`336a1dd`; `bd424c8` and `bfe5f95`).
- TCP-07 and TCP-08: no consequence found.
- P4: a documented constant.

Their premises stay: `ng_syn_window`, `ng_fin_edge`, `ng_fin_text`, `ng_send`'s #12 and NG-tw.

Reported upstream on 2026-10-31 (no PRs, the fix described in each issue): TCP-13 #1231, TCP-14 #1232,
TCP-10 #1233, TCP-11 #1234, TCP-02 #1235 (smoltcp-rs/smoltcp).

## 1. Record

| Finding | Premise removed | What the code does now | Upstream patch |
|---|---|---|---|
| TCP-14 | `ng_after_fin` (`process`, failure-log #14) | Once `rx_fin_received` is set, an in-window segment's text is ignored; the acceptability test and the rest of the segment's processing are unchanged | [tcp14.patch](upstream-patches/tcp14.patch) |
| TCP-02 | `opt_duration_ok` on `set_timeout`, `set_ack_delay` and `set_keep_alive` (NG-config, failure-log #2) | The three setters clamp the duration to 2^60 µs (`clamp_timer_duration`), so a clock reading plus a setting stays within `Instant` | [tcp02.patch](upstream-patches/tcp02.patch) |
| TCP-11 | `ng_send` #11 (`dispatch`, failure-log #11) | A fast retransmission is also capped by `flight_size()`: only text already sent is resent | [tcp11.patch](upstream-patches/tcp11.patch) |
| TCP-13 | `ng_ack` (`process`, failure-log #13) | A new field `remote_max_seq` (SND.MAX) is set at the ISS and moved by every segment sent that occupies sequence space. A retransmission timeout does not rewind it. An ACK past it is refused: with a reset in SYN-SENT and SYN-RECEIVED, with a challenge ACK afterwards | [tcp13.patch](upstream-patches/tcp13.patch) (also seven test fixtures that set `remote_last_seq`) |
| TCP-10 | `ng_fw1_syn` (`process`) and `ng_send` #10 (`dispatch`, failure-log #10) | `close()` in SYN-RECEIVED sets `close_pending` and stays there. The ACK of the SYN then moves to FIN-WAIT-1, or to CLOSING with the peer's FIN. An RST closes instead of re-listening. `reset()` clears the field | [tcp10.patch](upstream-patches/tcp10.patch) (also `test_syn_received_close`) |

## 2. How each fix was proved

### TCP-14

The overlap clause of `process_check_window`, "the text taken is the window's overlap", now holds only before
the peer's FIN. Every "text was taken" fact now carries `!rx_fin_received`. `lemma_text_phase` then gets from
the code what `ng_after_fin` used to assume: no text is taken after the FIN. The FIN-taking path
(`lemma_fin_phase`) needed nothing new, since it already required `!rx_fin_received`.

### TCP-02

`clamp_timer_duration` ensures `opt_duration_ok` of its result. The setters' `requires opt_duration_ok` is
gone, and `wf` keeps its clause unchanged.

### TCP-11

`built` records that a fast retransmission's text is no longer than what is in flight (`pl_b.len() <= d`).
In `lemma_emit_ok`, the fast-retransmit case then puts the text within `max_sent`, from the coupling
`una + d <= max_sent`. The disjunct over the peer's window, which needed #11, is gone. `lemma_send_post`
no longer requires #11.

### TCP-13

The coupling gains `max_ok(remote_max_seq, iss, max_sent)`: SND.MAX is the spec's `max_sent` past the ISS.
`max_ok` is opaque: only the proofs that need it reveal it, and the others carry it along unopened.
- `spec_ack_ok` records the new check, `wrap32(ack - remote_max_seq) <= 0`.
- `lemma_ack_le_max_sent` turns that check into `una + k <= max_sent`, the conclusion `ng_ack` used to
  assume. It does so through `lemma_wrapm_diff`: the wrapped difference of two wrapped offsets is their
  difference, when that difference is small.
- `lemma_max_sent_bound` supplies the range that this needs, `una <= max_sent <= una + 2^30 + 4`.
- `lemma_send_post` shows that `dispatch`'s update matches the spec's `Emit`. It uses `lemma_wrap32_plus_big`
  and `lemma_wrapm_shift`, and it relies on `dispatch` moving SND.MAX only for a segment of non-zero length,
  as `Emit` moves `max_sent`.
- The field-wise frames (`set_state`, `us_post`, `ur_post`, `same_rel_fields`) list the new field.
- `lemma_send_post` carries `#[verifier::rlimit(120)]`; it passes at 60.

### TCP-10

The coupling changes in three places:
- `fin_queued` holds in the FIN states, or in SYN-RECEIVED with `close_pending`;
- a pending close implies SYN-RECEIVED;
- LISTEN has none.

`una == 0` now implies SYN-SENT or SYN-RECEIVED only, where FIN-WAIT-1 was a third possibility.

The rest of the proof follows from that:
- `next_state` takes SYN-RECEIVED with a pending close to FIN-WAIT-1, or to CLOSING on a FIN.
- `us_post` clears the flag on any accepted segment in SYN-RECEIVED.
- `reset_frame` re-listens only without a pending close.
- `reset()` ensures the flag is clear.
- `lemma_emit_ok` no longer has a FIN-WAIT-1 case with the SYN unacknowledged.
- `lemma_ack_sync`, `lemma_data_rel` and `process_update_state` each have one more case to cover. The first
  two carry `#[verifier::rlimit(30)]`. `process_update_state` carries `#[verifier::rlimit(120)]` and passes
  at 60.

## 3. Checks

- Verus 0.2026.10.18 (`verus-1018`): `--verify-module ports::smoltcp::socket::tcp`, 228 verified, 0 errors,
  0 automatically chosen triggers.
- Upstream `master` `24bda3b4` with each patch, cargo 1.98.0: `cargo test --lib`, 681 passed.
- The witnesses of `scripts/bench/smoltcp/witness/witness.rs`, re-run with each patch applied:
  - TCP-14: `recv_slice` returns `Err(Finished)`.
  - TCP-11: the fast retransmission carries the 100 octets in flight.
  - TCP-02: no panic in the debug build.
  - TCP-13: the 100 octets stay queued and the next `dispatch` sends them.
  - TCP-10, case (a): the SYN|ACK is sent first, then the FIN at ISS + 1 after the ACK of the SYN.
  - TCP-10, case (b): FIN-WAIT-1 after the ACK of the SYN, the FIN at ISS + 1, and FIN-WAIT-2 once that
    FIN is acknowledged.
- The repository gate at `e2c079df` passed (format, lint, test, rolling, mako, drift): 7,206 verified, 0 errors, 0 trigger
  notes; the three audit-surface indexes match; Mako 413 verified, 0 errors.
