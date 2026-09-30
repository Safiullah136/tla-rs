# Rabia (SOSP'21): leaderless SMR via randomized consensus

## 1. Paper
"Rabia: Simplifying State-Machine Replication Through Randomization", SOSP 2021. H. Pan, J. Tuglu, N. Zhou, T. Wang, Y. Shen, X. Zheng, J. Tassarotti, L. Tseng, R. Palmieri (Boston College, UChicago, Michigan, Duke, Google, Lehigh). arXiv 2109.12616.
- Leaderless, in a single datacenter. Every replica keeps a priority queue of pending requests (ordered by timestamp). For each log slot, replicas run a **weak multi-valued consensus** (Weak-MVC) built on randomized binary consensus (Ben-Or style with a common coin).
- A slot can be forfeited (NULL), which gives "weak validity".
- There is no fail-over protocol, and log compaction and reconfiguration are trivial.
- The paper claims up to 1.5x EPaxos throughput with 3 replicas in one availability zone.

## 2. Spec
- **Mechanized proofs by the authors, for the Weak-MVC core only**: `proofs/ivy/weak_mvc.ivy` (384 lines; Ivy commit 83d08ee) and `proofs/coq/weak_mvc.v` (247 lines; Coq 8.13.2). Docker scripts are included.
- Ivy proves per-round invariants. Coq shows that these invariants imply agreement and validity.
- **The SMR layer** (PQ handling, forfeits, dedup, proxy batching) **is not formally specified or verified.**
- There is no TLA+. The paper has pseudocode (Algorithms 1–2).

## 3. Implementation
- **haochenpan/rabia**: Go. HEAD `bcc5545` (2023-03-16), 47 stars. Core `internal/` + `roles/` is 4.6K code lines (cloc). SOSP artifact badges: available, evaluated, reproduced.
- **Builds** (`go build .`, Go 1.22, `go 1.15` in go.mod).
- Also ships Redis-Raft integration and EPaxos/Paxos binaries (from zhouaea/epaxos and epaxos-single) for comparison.
- **Durability: none**. The only `Sync()` calls are for log files.
- **No pipelining**: the paper says "Rabia's implementation does not include pipelining". It uses client batching (10) and proxy batching (20–300).
- Published (GCP, 3 or 5 replicas with 4 CPUs each, same zone and multi-zone): up to 1.5x EPaxos in closed loop. Throughput is around 100K+ req/s; the crash experiment shows the lowest point at about 101K req/s. The paper erratum corrects Rabia's max batch size to 200.

## 4. Known bugs / critiques
- No published safety bug found.
- Aurora (H. Lu, J. Liu, K. Ren; IACR ePrint 2023/1463) argues that Rabia works only in one datacenter, does not scale in n, and only achieves weak validity. It also claims up to 8.7x higher throughput than Rabia.

## 5. Feasibility
- **Log-shaped**: a sequence of slots, each decided by Weak-MVC. This is the closest fit to ghost-log refinement in this slice.
- The abstract spec is a log of slots, each chosen from a proposal set or NULL. The randomized coin is harmless for safety (model it as nondeterministic choice).
- The Ivy invariants give a ready-made proof skeleton, and model-checking at 3 replicas and a few rounds is easy.
- Proof effort: probably close to Multi-Paxos, or smaller.
- Headroom: no pipelining and Go serialization. Pipelining, batching tuned per slot, and zero-copy would give clear wins. (The paper's "serialization is the bottleneck" remark is about Multi-Paxos; for EPaxos the paper names the dependency check as the bottleneck.)
- Benchmark: same-zone GCP, a few VMs, no WAN emulation. Easy to reproduce locally.

## 6. Verdict: **Recommended (rank 2)**
Rabia is the simplest spec-plus-proof path in this slice: log-shaped, with an authors' Ivy+Coq safety proof of the core and a LAN benchmark, and its implementation has documented headroom (no pipelining). The risks:
- it is not Paxos-family, and it is less famous than EPaxos;
- performance depends on replicas seeing the same oldest request, which holds only in one datacenter, so some reviewers will call the protocol niche;
- the SMR layer has no formal spec, so we would write one.
Check with the other slices; Rabia may be covered there too.
