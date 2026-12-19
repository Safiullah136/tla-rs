# SwiftPaxos (NSDI'24), plus the IMDEA multi-protocol code base

## 1. Paper
"SwiftPaxos: Fast Geo-Replicated State Machines", NSDI 2024. F. Ryabinin, A. Gotsman, P. Sutra.
- A leader-based protocol with a fast path. Replicas vote on the order in which they receive commands (dependencies), so a command executes in **2 message delays** without contention and **3** otherwise. That improves on Paxos without worsening the worst case.
- Not leaderless, but it belongs to the fast-path family and was built by the EPaxos*/Sutra group.

## 2. Spec
- **No TLA+.** The paper appendix (§A of the USENIX PDF) has **full pseudocode and rigorous hand proofs**: invariants 1–14, Validity, Integrity, Ordering, Liveness, Nontriviality.
- Model-checked: no evidence.
- No mechanized proof.

## 3. Implementation
- **imdea-software/swiftpaxos**: Go modules. `35c6936` (2026-08-17), 25 stars, pushed 2026-08-17 (active).
- **Builds**: `go build ./...` OK with Go 1.22.
- It is a multi-protocol code base derived from otrack/epaxos. Protocol code sizes:

  | Directory | Contents | Lines |
  |---|---|---|
  | `swift/` | SwiftPaxos | 5,555 |
  | `epaxos/` | corrected EPaxos, with vbal | 2,918 |
  | `curp/` | CURP over N²Paxos | 1,984 |
  | `paxos/` | Paxos | 1,294 |
  | `n2paxos/` | N²Paxos | 1,257 |
  | `fastpaxos/` | Fast Paxos with uncoordinated collision recovery | 404 |

- Durability: fsync code exists in `paxos/` and `epaxos/` (inherited `-durable`-style).
- SwiftPaxos batches fast acks (`NewBatcher(r, 16, …)`).
- There is a "Flint" tool that predicts latency for a set of AWS regions.
- Published numbers are **WAN**: EC2, 5 replica regions plus 13 regions in total for clients. Examples:
  - no-conflict throughput: EPaxos 7.8K ops/s vs Paxos 6.3K ops/s at ≈260 ms;
  - "throughput up to 2.9x better" in YCSB mixes;
  - 16–29% lower average latency than Paxos.

## 4. Known bugs
None published.

## 5. Feasibility
- The abstract spec is manageable: Paxos-like leader ordering plus a fast-path vote on dependencies. It is simpler than EPaxos* recovery, and the hand proof is written in invariant style, which maps well onto our method.
- Their harness (in the same repo) runs EPaxos, CURP, Fast Paxos and Paxos side by side, which gives rich baselines.
- But all published numbers are geo-distributed and latency-dominated; throughput is small (thousands of ops/s) because of 13-region deployments. Beating them means reproducing a 13-region EC2 setup or netem emulation, and the win would be about CPU efficiency only if we also run LAN experiments they did not publish.

## 6. Verdict: **Optional**
Good hand-proved spec, an active Go code base, and a strong group. But the headline benchmark is WAN latency, where implementation speed hardly matters, so "our verified Rust beats theirs" would have to come from throughput runs the authors did not publish. Its code base is, however, the best source for the corrected-EPaxos baseline (see epaxos.md).
