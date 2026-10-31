# smoltcp issue drafts (2026-10-31)

Drafts for smoltcp-rs/smoltcp. **Posted 2026-10-31** by ZhangZihao270 as #1231–#1235 (one issue per file, in this order). Each draft corresponds to one of our findings
(`docs/ghost-log/smoltcp/findings.md`), was re-checked on upstream `main` 24bda3b, and carries a test
module taken verbatim from `scripts/bench/smoltcp/witness/witness.rs`. The changes to the module are the
module wrapper, the test names, the printed label, and one unused helper removed.

| File | Finding | Priority |
|---|---|---|
| 01-ack-of-unsent-data.md (#1231) | TCP-13 | high (data loss) |
| 02-text-after-fin.md (#1232) | TCP-14 | high (read past EOF) |
| 03-close-in-syn-received.md (#1233) | TCP-10 (a, b) | high (an honest peer is stuck) |
| 04-fast-retransmit-past-window.md (#1234) | TCP-11 | medium |
| 05-keep-alive-overflow.md (#1235) | TCP-02 | low (configuration) |

Not drafted:
- TCP-05 and TCP-09: already reported upstream, as #1227 and #1228.
- TCP-06 and TCP-12: fixed on main, by 336a1dd and by bd424c8 / bfe5f95.
