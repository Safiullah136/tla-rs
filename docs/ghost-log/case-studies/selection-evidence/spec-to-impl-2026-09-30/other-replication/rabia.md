# Rabia (randomized SMR)

Surveyed 2026-09-30. Clone: `scratchpad/cat4/repos/haochenpan_rabia`. Paper text: `scratchpad/cat4/papers/rabia.txt` (arXiv 2109.12616).

## 1. Paper
- H. Pan, J. Tuglu, N. Zhou, T. Wang, Y. Shen, X. Zheng, J. Tassarotti, L. Tseng, R. Palmieri. "Rabia: Simplifying State-Machine Replication Through Randomization." SOSP 2021. It earned the Available, Evaluated and Reproduced artifact badges.
- Rabia is leaderless SMR for a single datacenter, and it is not Paxos-family.
  - Each replica keeps a priority queue of pending requests ordered by timestamp.
  - For each log slot, the replicas run one instance of **Weak-MVC**: an exchange stage, then a Ben-Or randomized binary consensus with a **common coin**, implemented as a pseudo-random generator with a shared seed.
  - A slot may be forfeited, which decides NULL.
- There is no leader, no fail-over protocol, and log compaction is trivial.
- Failure model: fail-stop with no recovery.

## 2. Spec and proofs
- **Authors' machine-checked proofs:** in the repo under `proofs/`.
  - `proofs/ivy/weak_mvc.ivy` (384 lines, Ivy 1.7): the inductive invariants of Weak-MVC's binary consensus. Examples: decisions in one phase agree; value-locking propagates across phases.
  - `proofs/coq/weak_mvc.v` (247 lines): proves that agreement and validity follow from those invariants. The paper also gives a probabilistic termination (liveness) argument by hand.
  - Both come with Dockerfiles and `run.sh`.
- **Scope gap:** only a *single* Weak-MVC instance is proved. The SMR layer is given only as pseudocode (Algorithm 1). That layer covers the priority queue, slot sequencing, proxy replies and the "ask others for a missed proposal" catch-up. It has no formal model.
- There is no TLA+ spec. We would write the abstract spec ourselves; it is small.

## 3. Implementation
- Repo: https://github.com/haochenpan/rabia, commit `bcc5545fde5e57bb39e0657cdfe92e6159beccd5`, last push 2023-03-16, 47 stars, Go.
- Protocol code: about 4.6K lines of Go (`internal/`, `roles/`, `main.go`). It also bundles RedisRabia and Paxos/EPaxos baseline binaries from `zhouaea/epaxos`.
- Builds on this machine with Go 1.22 (`go build` succeeded).
- Durability: none; the state is in memory. In the Redis experiments, persistence was turned off in every system.
- Batching:
  - client batching (10–20);
  - proxy batching (15–20, max 200; see `docs/errata.md`).
- **No pipelining.** The paper says Rabia processes one slot at a time.
- Benchmark: GCP, 3 or 5 replicas on e2-highmem-4 (4 vCPU, 32 GB), 1–3 client VMs with 30 vCPU, one zone, about 0.25 ms RTT, 16 B requests, 50% writes. Scripts are in `deployment/` and the AE instructions PDF is in the repo.
- **Published numbers:**
  - Without batching (Table 1): Rabia 2,459 req/s, median latency 1.35 ms. For comparison: EPaxos 11,480; Paxos 12,993; EPaxos without pipelining 2,561; Paxos without pipelining 1,209.
  - With batching (Fig. 4a, read off the plot, so approximate): Rabia about 400–450K req/s against EPaxos about 300K and Paxos about 200K, with median latency under about 10 ms. The paper claims up to 1.5x EPaxos.
  - With 5 replicas, or across zones, Rabia drops to be comparable with EPaxos. The cause is O(n²) messages.
  - RedisRabia is comparable to Redis synchronous replication and 2.5x RedisRaft when batched.

## 4. Known bugs and prior verification
- No safety bug published that I could find.
- Critiques: Murat Demirbas's review notes the lack of pipelining and a comparison against unoptimized vanilla Multi-Paxos. The paper's own errata fixes a batch-size typo.
- Prior verification: the authors' Ivy + Coq proofs of Weak-MVC.

## 5. Feasibility
- **Spec:** we would write an abstract, model-checkable spec with per-slot Weak-MVC and a log of decided (batch | NULL) values.
- The coin can be a nondeterministic choice in the spec, because safety does not depend on it. The implementation can then use any deterministic shared seed.
- The safety proof is small: Ben-Or-style phase and value-lock invariants, which the Ivy file already lists, plus slot-wise log agreement.
- **Headroom:** high.
  - The baseline is Go with GoGo-protobuf, no pipelining, and a 4-vCPU VM.
  - A Rust replica could run several slots concurrently while still deciding in order; the paper lists pipelining as future work. It could also use zero-copy batching.
  - That should credibly beat about 400K req/s on the same GCP shape.
  - The single-threaded core is not a handicap, because Rabia's replicas do symmetric, lightweight work.
- **Risks:**
  - The baseline is widely seen as weak, so "beating Rabia" may impress less.
  - Performance is sensitive to network stability: more NULL slots under reordering.
  - Pipelining changes the protocol, so the abstract spec must allow concurrent slots, and the safety argument across slots is our own.
  - The fail-stop, no-recovery model limits what counts as "complete".

## 6. Verdict: **Recommended**
Rabia is non-Paxos and small. Its safety core is already machine-proved by the authors (Ivy + Coq), and its Go implementation is unpipelined, in-memory and runs on commodity GCP VMs, which leaves clear headroom for a verified Rust version. The main weaknesses are the credibility of the baseline and the fact that the SMR layer has only pseudocode. Both are manageable, because our own abstract spec replaces the pseudocode.
