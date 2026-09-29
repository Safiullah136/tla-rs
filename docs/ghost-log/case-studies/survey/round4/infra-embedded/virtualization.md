# Virtualization: Firecracker vsock connection state machine; rust-vmm virtio-queue; VMMs

Surveyed 2026-09-29. Clones: `repos/firecracker` (sparse: `src/vmm/src/devices/virtio`, 0dd90d4, 2026-09-29),
`repos/vm-virtio` (87bf424, 2026-07-09).

## rust-vmm `virtio-queue`: fails 1 and 8
- rust-vmm/vm-virtio is **archived** ("This is a public archive. The code now lives in the mono-repo:
  https://github.com/rust-vmm/rust-vmm/"); 473★. `virtio-queue` 3,393,779 downloads / 1,162,943 recent, 29
  reverse deps (Firecracker is not one; cloud-hypervisor, vhost-user backends are).
- The queue *is* guest shared memory: descriptor table and avail/used rings are written by the guest
  concurrently. Shape greps over `virtio-queue/src`: unsafe 19, atomic/fence 22, Mutex 7.
- Prior work: Kani harnesses in `virtio-queue/src/queue/verification.rs` (3 `kani::proof`).
- Verdict **No** (criteria 1 and 8).

## Firecracker vsock `csm/`: sync but tiny, guest side in C
| | |
|---|---|
| URL / stars | firecracker-microvm/firecracker, 37,027★, pushed 2026-09-29; AWS Lambda / Fargate |
| Core | `vsock/csm/connection.rs` 377 + `txbuf.rs` 76 + `csm/mod.rs` 64 = **517** code lines (`notest.py`); muxer (`unix/*`) 735 more |
| Shape | csm: 0 async / unsafe / atomic / Mutex / Arc. `unix/muxer.rs` 4 `unsafe` (libc sockets). `packet.rs:182,226,327` 3 `unsafe` (guest descriptor chains) |
| Guest memory | The 44-byte header is copied into hypervisor memory (`packet.rs:189-196` "A copy of the vsock packet's 44-byte header, held in hypervisor memory"); payload stays in guest memory as an `IoVecBuffer`. Treating payload bytes as opaque host data keeps the CSM itself within criterion 1. |
| Property | Credit flow control (virtio spec, vsock device): the host never has more than `peer_buf_alloc - (tx_cnt - peer_fwd_cnt)` bytes outstanding to the guest (`connection.rs:60-66` comment, `:218` `min(pkt.buf_size(), self.peer_avail_credit())`, `:292-295`); in-order byte stream per connection; RST/shutdown handling. |
| Spec | OASIS virtio 1.2 (vsock device section), normative. The peer is Linux `net/vmw_vsock/virtio_transport_common.c` (C), so only one endpoint is Rust. |
| Prior work | Firecracker's own Kani harnesses: 16 in `devices/virtio/queue.rs`, 2 in `iovec.rs`, **none in vsock** (`grep -rn kani::proof`). |
| Bugs | 119 issues mention vsock; `label:"Type: Bug"` + vsock = 27. #5475 (2025) guest→host data corruption with guest kernel 6.17, fixed in PR #5485 in the **iovec** read/write path (guest-memory layer, not the CSM). #5969, #4736, #4811 snapshot-restore hangs (liveness). #2539 (2021) vsock event handling in muxer. |
| Evaluation | Excellent in principle: swap the CSM in a Firecracker build and run iperf-over-vsock / a Lambda-like guest agent. |

Verdict **No**: 517 lines is too thin for an OSDI case study, the interesting peer is C, and the real bugs
live in the guest-memory data path (iovec) that criterion 1 excludes and that Kani already targets.

## cloud-hypervisor (6,268★), crosvm (1,319★), propolis (Oxide, 271★)
Not cloned; judged from architecture. Devices run in per-device threads over guest shared memory
(virtqueues), with vCPU threads, `Arc<Mutex>` device state and epoll loops. Fail criterion 1 for the same
reason as virtio-queue. **No**, not measured.
