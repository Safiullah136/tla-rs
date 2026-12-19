# tikv/raft-rs — baseline (already done)

- Repo: https://github.com/tikv/raft-rs, Raft, Rust, ~6K LOC core (`raft.rs`, `raft_log.rs`, `raw_node.rs`, `tracker/`, `quorum/`), pure synchronous state machine (`RawNode::step / ready / advance`), no async, no unsafe, no atomics.
- Spec + safety proof: pre-existed in this repo (tla-rs Raft atomic spec, 17 actions; distributed model + inductive safety proof).
- Our pipeline: A1 port (98% verbatim) → A2 verified region → A3 ghost-log instrumentation (17/17 actions) → A4 composition theorem. Port+instrumentation+composition ≈ 1 week of sessions once spec/proof existed.
- Specula (paper Table 1: 3 new (1 confirmed), total 4): #511 PreVote+priority zero-term panic (known, open) — panic, findable via Verus panic-freedom once prevote+priority are inside the gate and aborts are obligations; transfer blocked by priority (liveness) — no; removed leader keeps heartbeating (liveness, PR #584 by Specula's first author, open) — no; joint auto-leave stall (liveness) — no. Specula's own MC: 500M+ states, 0 safety violations; all four bugs came from code review, not TLC.
- Verdict: done; serves as the calibration point for effort and for the "0 safety bugs in the gate" claim.
