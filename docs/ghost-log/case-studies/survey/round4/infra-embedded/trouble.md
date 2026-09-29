# embassy-rs/trouble: BLE host, L2CAP LE credit-based channels

Surveyed 2026-09-29, clone `repos/trouble` at b6043f5 (2026-09-25).

## Identity
| | |
|---|---|
| URL | https://github.com/embassy-rs/trouble, MIT/Apache-2.0 |
| Stars / last push | 449 / 2026-09-25 |
| crates.io | `trouble-host` 318,759 total / 99,917 recent, 10 reverse deps; `bt-hci` 782,325 |
| Activity | 523 commits since 2025-09-29, 67 contributors |
| Users | The BLE host of the embassy ecosystem (nRF via nrf-sdc, ESP32 via esp-radio, RP2040/CYW43). README: "future goal of qualification", so not Bluetooth-qualified. |

## Code shape
- `no_std`, async. L2CAP state in `ChannelManager` behind `RefCell` (`channel_manager.rs:128-132`
  `channel()` / `channel_mut()` return `Ref`/`RefMut`), shared by the host runner task and every
  application channel future; wakers link them (`credit_waker`, `disconnect_waker`).
- The protocol handlers are sync: `received` (`:520`, consumes one credit per K-frame), `dispatch` (`:548`),
  `signal` (`:627`), `handle_connect_request/response` (`:748/:793`), `handle_credit_flow` (`:840`),
  `handle_disconnect_*` (`:874/:896`). Sending (`send :966`, `flow_control :1108`) is async.
- Sizes (`notest.py`): channel_manager 1,376; connection_manager 1,352; l2cap.rs 351 + sar.rs 121;
  att.rs 825; attribute_server 767; gatt.rs 1,520; host.rs 1,872; security_manager 5,173; host/src total 22,533.
- Shape greps (`shape.sh`):

  | File | async fn | .await | unsafe | atomic | Mutex | Rc/RefCell |
  |---|---|---|---|---|---|---|
  | channel_manager.rs | 13 | 19 | 0 | 0 | 0 | 9 |
  | connection_manager.rs | 11 | 12 | 0 | 0 | 0 | 9 |
  | att.rs | 0 | 0 | 0 | 0 | 0 | 0 |
  | host.rs | 20 | 70 | 1 | 0 | 3 | 14 |

## Safety property
LE credit-based flow control (Bluetooth Core Specification, Vol 3 Part A, LE Credit Based Flow Control Mode; section number not checked): a sender never transmits a K-frame
without a credit; the receiver's credit counter never exceeds 65535 and never goes negative; an SDU is
reassembled only from K-frames of its own channel and never exceeds the negotiated MTU/MPS. Two-party,
crisp. Code: `CreditFlowControl` (`:1545-1575`), overflow disconnect in `handle_credit_flow` (`:851-863`).

## Spec source
Bluetooth Core Specification (normative, free). No model of L2CAP credits known; formal BLE work targets
pairing (Tamarin/ProVerif). Nothing code-level on trouble.

## Bug signal
193 issues, **0 `label:bug`** (no labels used), 41 mention l2cap, 24 panic, 2 credit.
- #563 (closed 2026-03) `L2capChannel::accept/listen` race conditions: several connection requests before
  `listen` wakes leave channels in a zombie `Connecting` state.
- #619 (open 2026-06) `GattClient::new` hangs when the ATT MTU was already negotiated (liveness).
- #232 MTU handshake results in default size. Mostly interop/usability; no credit-accounting bug found.

## Evaluation
Replace `channel_manager` in the `ble_l2cap_central/peripheral` examples on nRF52840 and stream data to a
Linux BlueZ peer at full throughput (the repo ships `benchmarks/`). Real hardware, modest scale.

## Criteria
| # | | Evidence |
|---|---|---|
| 1 | △ | sync handlers, but state in `RefCell` shared across futures; send path async |
| 2 | ✓ | credit accounting and SDU bounds |
| 3 | ✓ | Bluetooth Core spec |
| 4 | △ | channel_manager 1.4K is thin; the natural unit (L2CAP + ATT + connection manager) is ≈4K but mixed with async |
| 5 | △ | 318K downloads, embassy ecosystem, no named product |
| 6 | △ | dev boards + BlueZ; benchmarks exist |
| 7 | ✗ | no credit/SDU safety bug on record; #563 is a resource leak |
| 8 | ✓ | none |
| 9 | ✓ | BLE is new, but credit flow control is close to TCP windows (smoltcp) |

## Verdict: **No / weak Optional**. The property is clean but overlaps TCP's window story already covered by
smoltcp, the bug evidence is thin, and the state is shared across futures.
